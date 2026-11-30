import Lake
open Lake DSL

package «collatz-bridge-axiom-posdens» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`warningAsError, false⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require CollatzPosDens from git
  "https://github.com/AxiomMath/CollatzPositiveDensity.git" @ "c2e1f71e5ac8f54292d633cda70d23853c4e2c42"

/-- Build `SolveCollatzCore` (`Challenge`, `Collatz.Core.StatementBridge`,
`Collatz.Known.PositiveDensityBridge`) in the isolated `core/` sub-package (without
`CollatzPosDens` in the same Lake workspace, avoiding the `Challenge` module-name collision),
trace all core inputs, and stage its compiled `.olean`/`.ilean`/`.ir` artifacts into
`.lake/build/lib/lean/`. -/
target solveCollatzCore pkg : Unit := do
  let coreDir := pkg.dir / "core"
  let rootDir := pkg.dir / ".." / ".."
  let mods : Array System.FilePath := #[
    "Challenge",
    "Collatz/Core/StatementBridge",
    "Collatz/Known/PositiveDensityBridge"
  ]
  let inputFiles :=
    #[coreDir / "lakefile.toml", coreDir / "lean-toolchain"] ++
      mods.map fun m => rootDir / s!"{m}.lean"
  let inputJobs ← inputFiles.mapM (m := FetchM) fun f => inputTextFile f
  (Job.collectArray inputJobs "SolveCollatzCore").mapM fun _ => do
    let depTrace ← getTrace
    let stamp := pkg.buildDir / "solveCollatzCore.stamp"
    let traceFile := System.FilePath.mk <| stamp.toString ++ ".trace"
    let dstLib := pkg.leanLibDir
    let missing ← mods.anyM fun mod =>
      return !(← (dstLib / s!"{mod}.olean").pathExists)
    if missing then
      removeFileIfExists stamp
    buildUnlessUpToDate stamp depTrace traceFile do
      let lakeExe := (← getLakeInstall).lake
      proc {
        cmd := lakeExe.toString
        args := #["build", "SolveCollatzCore"]
        cwd := some coreDir
      }
      let srcLib := coreDir / ".lake" / "build" / "lib" / "lean"
      let exts := #["olean", "olean.server", "olean.private", "ilean", "ir"]
      for mod in mods do
        for ext in exts do
          let src := srcLib / s!"{mod}.{ext}"
          let dst := dstLib / s!"{mod}.{ext}"
          if ← src.pathExists then
            if let some parent := dst.parent then
              IO.FS.createDirAll parent
            IO.FS.writeBinFile dst (← IO.FS.readBinFile src)
      IO.FS.createDirAll pkg.buildDir
      IO.FS.writeFile stamp s!"{depTrace.hash}\n"

@[default_target]
lean_lib Bridge where
  roots := #[`Bridge, `Bridge.PositiveDensity, `Bridge.Audit]
  leanOptions := #[⟨`warningAsError, true⟩]
  extraDepTargets := #[`solveCollatzCore]
