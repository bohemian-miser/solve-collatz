import Lake
open Lake DSL

package «collatz-bridge-axiom-posdens» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require CollatzPosDens from git
  "https://github.com/AxiomMath/CollatzPositiveDensity.git" @ "c2e1f71e5ac8f54292d633cda70d23853c4e2c42"

/-- Build `SolveCollatzCore` (`Challenge`, `Collatz.Core.StatementBridge`,
`Collatz.Known.PositiveDensityBridge`) in the isolated `core/` sub-package (without
`CollatzPosDens` in the same Lake workspace, avoiding the `Challenge` module-name collision)
and stage its compiled `.olean`/`.ilean` artifacts into `.lake/build/lib/lean/`. -/
target solveCollatzCore pkg : Unit := Job.async do
  let coreDir := pkg.dir / "core"
  let lakeExe := (← getLakeInstall).lake
  proc {
    cmd := lakeExe.toString
    args := #["build", "SolveCollatzCore"]
    cwd := some coreDir
  }
  let srcLib := coreDir / ".lake" / "build" / "lib" / "lean"
  let dstLib := pkg.leanLibDir
  let mods : Array System.FilePath := #[
    "Challenge",
    "Collatz/Core/StatementBridge",
    "Collatz/Known/PositiveDensityBridge"
  ]
  let exts := #["olean", "olean.server", "olean.private", "ilean", "ir"]
  for mod in mods do
    for ext in exts do
      let src := srcLib / s!"{mod}.{ext}"
      let dst := dstLib / s!"{mod}.{ext}"
      if ← src.pathExists then
        if let some parent := dst.parent then
          IO.FS.createDirAll parent
        IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

@[default_target]
lean_lib Bridge where
  roots := #[`Bridge, `Bridge.PositiveDensity, `Bridge.Audit]
  extraDepTargets := #[`solveCollatzCore]
