/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
import Lean.CoreM
import Lean.Replay
import Lake.Load.Manifest

open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines args.head!).map String.toName
  let mut here : NameSet := {}
  for n in mods do here := here.insert n
  let mut roots : Array Import := #[]
  let mut allMods : Array (Name × ModuleData) := #[]
  for module in mods do
    let mFile ← findOLean module
    unless (← mFile.pathExists) do
      throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
    -- Load all module data parts (exported, server, private)
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then
        fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
    let (mod, _) := parts[0]
    for dep in mod.imports do
      if !here.contains dep.module then roots := roots.push dep
    allMods := allMods.push (module, parts[parts.size-1].1)
  IO.println s!"checking {mods.size} modules"
  let (_, s) ← importModulesCore roots (globalLevel := .exported) |>.run
  let env ← finalizeImport s roots {} 0 false false (level := .exported) (isModule := true)
  let mut ker := env.toKernelEnv
  let mut cnt := 0
  for (n,md) in allMods do
    let mut fresh := {}
    for k in md.constNames, ci in md.constants do
      if let some old := ker.find? k then
        unless old.type == ci.type do throw <| IO.userError s!"conflicting declaration {k}"
      else
        fresh := fresh.insert k ci
    try
      ker ← ker.replay fresh
    catch ex =>
      IO.eprintln s!"failed in {n}"
      throw ex
    cnt := cnt + md.constNames.size
    IO.println s!"replayed {n}"
    if cnt % 20 == 0 then (← IO.getStdout).flush
  for name in [`AbsoluteHodge.deligne, `AbsoluteHodge.deligne_complex] do
    let some (.thmInfo _) := ker.find? name | throw <| IO.userError s!"missing theorem {name}"
  IO.println s!"reached both theorems, {mods.size} modules, {cnt} entries"
