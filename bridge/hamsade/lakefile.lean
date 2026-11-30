import Lake
open Lake DSL

package «collatz-bridge-hamsade» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`warningAsError, false⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require collatz_mcycles from git
  "https://github.com/hamsade-google/collatz-mcycles-lean.git" @ "7938ce2ba880e376d163e0a984bb865c38af2d3a"

/-- Build `SolveCollatzCore` (`../../Challenge.lean` and the pure-core `Collatz.*` slice) in
`core/` so its `Challenge` module stays disjoint from `collatz_mcycles`'s `Challenge` library,
and copy the resulting `.olean`/`.ilean` artifacts into `Bridge`'s library directory. -/
target solveCollatzCore pkg : Unit := do
  let coreDir := pkg.dir / "core"
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["build"]
    cwd := coreDir
  }
  if out.exitCode != 0 then
    error s!"SolveCollatzCore build failed:\n{out.stdout}\n{out.stderr}"
  let srcLib := coreDir / ".lake" / "build" / "lib" / "lean"
  let dstLib := pkg.leanLibDir
  IO.FS.createDirAll dstLib
  let cpOut ← IO.Process.output {
    cmd := "cp"
    args := #["-a", s!"{srcLib}/.", dstLib.toString]
  }
  if cpOut.exitCode != 0 then
    error s!"Copying SolveCollatzCore artifacts failed:\n{cpOut.stderr}"
  return .nil

@[default_target]
lean_lib Bridge where
  roots := #[`Bridge, `Bridge.MCycles, `Bridge.Audit]
  needs := #[solveCollatzCore]
