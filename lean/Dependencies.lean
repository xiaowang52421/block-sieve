import BSV2
import Lean

/-!
Declaration-dependency audit for the classical and adaptive unit-step programs.

The graph contains constants in declaration types and values, including opaque
and private declarations. For inductives it also follows constructor types and
for recursors their computation rules. We expand every declaration whose
module can import BSV2, directly or transitively. Other modules cannot contain
references to BSV2 declarations by Lean's import discipline. We compute this
set of potentially relevant modules from the loaded module headers.
-/

open Lean Elab Command

namespace DependencyAudit

structure Audit where
  visited : Nat
  expanded : Nat
  boundary : Nat
  paths : Array (Option (List Name))
  modules : Std.HashMap Name Nat

def route (pred : Std.HashMap Name Name) (root : Name) :
    Nat → Name → List Name → Except String (List Name)
  | 0, _, _ => .error "dependency path exhausted its fuel"
  | fuel + 1, n, suffix =>
    if n == root then .ok (n :: suffix)
    else match pred.get? n with
      | none => .error s!"missing predecessor of {n}"
      | some p => route pred root fuel p (n :: suffix)

def moduleCone (env : Environment) : Except String (Array Bool) := do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  if names.size != data.size then
    throw "module names and module data have different lengths"
  let mut reverse : Array (Array Nat) := Array.replicate names.size #[]
  for i in [:names.size] do
    for imp in data[i]!.imports do
      let some j := env.getModuleIdx? imp.module
        | throw s!"missing imported module {imp.module} in {names[i]!}"
      reverse := reverse.modify j.toNat (·.push i)
  let mut cone := Array.replicate names.size false
  let mut queue : Array Nat := #[]
  for i in [:names.size] do
    if (`BSV2).isPrefixOf names[i]! then
      cone := cone.set! i true
      queue := queue.push i
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    for child in reverse[n]! do
      unless cone[child]! do
        cone := cone.set! child true
        queue := queue.push child
  return cone

def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let mut ds := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => ds := ds ++ v.value.getUsedConstants
  | .thmInfo v => ds := ds ++ v.value.getUsedConstants
  | .opaqueInfo v => ds := ds ++ v.value.getUsedConstants
  | .inductInfo v => ds := ds ++ v.ctors.toArray
  | .recInfo v =>
    for rule in v.rules do
      ds := ds ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return ds

def audit (env : Environment) (cone : Array Bool) (root : Name)
    (targets : Array Name) : Except String Audit := do
  let mut queue := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut pred : Std.HashMap Name Name := {}
  let mut modules : Std.HashMap Name Nat := {}
  let mut i := 0
  let mut expanded := 0
  let mut boundary := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some ci := env.find? n | throw s!"missing constant {n}"
    let some idx := env.getModuleIdxFor? n | throw s!"missing module origin for {n}"
    if h : idx.toNat < cone.size then
      if cone[idx.toNat] then
        expanded := expanded + 1
        let modName := env.header.moduleNames[idx.toNat]!
        modules := modules.insert modName ((modules.getD modName 0) + 1)
        for d in dependencies ci do
          unless seen.contains d do
            seen := seen.insert d
            pred := pred.insert d n
            queue := queue.push d
      else
        boundary := boundary + 1
    else
      throw s!"invalid module index {idx.toNat} for {n}"
  let mut paths := #[]
  for target in targets do
    if seen.contains target then
      let p ← route pred root (queue.size + 1) target []
      paths := paths.push (some p)
    else
      paths := paths.push none
  return { visited := i, expanded, boundary, paths, modules }

def classicalTargets : Array Name := #[
  "BSV2.RAM.Main.staged_classical".toName,
  "BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Provider.classical_valid".toName
]

def adaptiveTargets : Array Name := #[
  "BSV2.RAM.Main.staged_adaptive".toName,
  "BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Provider.adaptive_valid".toName,
  "BSV2.Appendix.Gen.machines_exist".toName,
  "BSV2.Appendix.Gen.suite_exists".toName,
  "BSV2.Appendix.Gen.Emit.Bank.compilers".toName,
  "BSV2.Appendix.Gen.engine_exists".toName,
  "BSV2.Appendix.Gen.accepted".toName,
  "BSV2.Appendix.Gen.Engine.table_correct".toName,
  "BSV2.Appendix.Gen.Engine.selected_correct".toName,
  "BSV2.Appendix.Gen.compile_good".toName,
  "BSV2.Appendix.Gen.generated".toName
]

def sharedTargets : Array Name := #[
  "BSV2.RAM.parameter_eventually".toName,
  `BSV2.Primes.sharp_supply, `BSV2.Primes.one_sided, `BSV2.Primes.mean_bound,
  `BombieriVinogradov.VaughanMeanValue.vaughanMeanValue,
  `BombieriVinogradov.SiegelWalfisz.characterChebyshevExceptional
]

/- These modules implement the finite Fourier script, its proof and its
   generation. The assertion is about declarations actually reached from the
   roots, not merely imported modules. -/
def fastModules : Array Name := #[
  `BSV2.AppendixEngine, `BSV2.AppendixEngineExists, `BSV2.AppendixSearch,
  `BSV2.AppendixUniformCharge, `BSV2.AppendixGenerate, `BSV2.AppendixBank,
  `BSV2.AppendixBankProgram, `BSV2.AppendixUniformSearch, `BSV2.AppendixFiniteScript,
  `BSV2.AppendixPencilScript, `BSV2.AppendixRepairScript, `BSV2.AppendixSaving,
  `BSV2.AppendixRate, `BSV2.AppendixPrediction, `BSV2.AppendixFactors,
  `BSV2.AppendixMatrix, `BSV2.AppendixAmplify, `BSV2.AppendixPlan,
  `BSV2.AppendixSubspace, `BSV2.AppendixOrthogonal, `BSV2.AppendixShared,
  `BSV2.AppendixLabels, `BSV2.AppendixBinomial, `BSV2.AppendixRule,
  `BSV2.AppendixRecurrence, `BSV2.AppendixChannelScripts, `BSV2.AppendixSpectralScript,
  `BSV2.AppendixKernel, `BSV2.AppendixDFT, `BSV2.AppendixShearTable
]


def classicalRoots : Array Name := #[
  `BSV2.RAM.Machine.UnitStep.classical, `BSV2.Paper.classical_algorithm, `BSV2.Paper.quarter,
  `BSV2.Paper.quarter_rom, `BSV2.RAM.Ascending.quarter
]

def adaptiveRoots : Array Name := #[
  `BSV2.RAM.Machine.UnitStep.uniform, `BSV2.Paper.uniform_algorithm,
  `BSV2.Paper.single, `BSV2.Paper.main, `BSV2.Paper.single_rom,
  `BSV2.RAM.Ascending.single, `BSV2.RAM.Ascending.main
]

def ascendingRoots : Array Name := #[
  `BSV2.RAM.Ascending.quarter, `BSV2.RAM.Ascending.single, `BSV2.RAM.Ascending.main
]

def imageRoots : Array Name := ascendingRoots ++ #[
  `BSV2.Paper.quarter_rom, `BSV2.Paper.single_rom
]

def ascendingTargets : Array Name := #[
  `BSV2.RAM.Ascending.unpack_ok, `BSV2.RAM.Ascending.pack_ok
]

def imageTargets : Array Name := #[
  `BSV2.Paper.stored_image, `BSV2.RAM.Machine.UnitStep.StaticROM.stepROM_eq
]

set_option maxHeartbeats 1000000000 in
run_cmd do
  let env ← getEnv
  let cone ← match moduleCone env with
    | .ok c => pure c
    | .error e => throwError "{e}"
  let targets := classicalTargets ++ adaptiveTargets ++ sharedTargets ++
    ascendingTargets ++ imageTargets
  for target in targets do
    unless (env.find? target).isSome do
      throwError "missing audit target {target}"
  for modName in fastModules do
    unless (env.getModuleIdx? modName).isSome do
      throwError "missing Fourier module {modName}"
  for root in classicalRoots ++ adaptiveRoots do
    let result ← match audit env cone root targets with
      | .ok r => pure r
      | .error e => throwError "{e}"
    let adaptive := adaptiveRoots.contains root
    let required := (if adaptive then adaptiveTargets else classicalTargets) ++ sharedTargets ++
      (if ascendingRoots.contains root then ascendingTargets else #[]) ++
      (if imageRoots.contains root then imageTargets else #[])
    for j in [:targets.size] do
      let target := targets[j]!
      let expected := required.contains target
      unless result.paths[j]!.isSome == expected do
        throwError "unexpected dependency status {root} -> {target}"
      if let some ns := result.paths[j]! then
        if root == `BSV2.Paper.classical_algorithm || root == `BSV2.Paper.uniform_algorithm then
          IO.println s!"PATH {root} -> {target} {ns}"
    for modName in fastModules do
      unless (result.modules.getD modName 0 > 0) == adaptive do
        throwError "unexpected module dependency {root} -> {modName}"
    let branch := if adaptive then "adaptive" else "classical"
    IO.println s!"DEPENDENCY {root} {branch} anchors={targets.size} modules={fastModules.size} expanded={result.expanded} boundary={result.boundary}"
end DependencyAudit
