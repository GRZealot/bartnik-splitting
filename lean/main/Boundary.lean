import BartnikCheck
import Lean
open Lean

/- Expand project declarations occurring in the local input types.
For structure types also visit constructors, so a renamed wrapper
around the old conclusions would not be hidden by an opaque record type.
This checks names, not logical equivalence of differently stated predicates. -/
run_elab
  let env ← getEnv
  let mut queue : List Name := []
  -- Inspect the complete statement without adding constants from its proof.
  let some root := env.find? ``BartnikCheck.maximizing_pair
    | throwError "missing final statement"
  for k in root.type.getUsedConstants do
    if (`BartnikCheck).isPrefixOf k then queue := k :: queue
  let mut seen : NameSet := {}
  let forbidden := [``BartnikCheck.CylinderData, ``BartnikCheck.Centre, ``BartnikCheck.Background,
    ``BartnikCheck.SlideAt, ``BartnikCheck.NearTop, ``BartnikCheck.TubeEnergy, ``BartnikCheck.RegularData, ``BartnikCheck.Chart, ``BartnikCheck.LocalTests,
    ``BartnikCheck.LocalData, ``BartnikCheck.Geometry, ``BartnikCheck.PhaseBox,
    ``BartnikCheck.Stability, ``BartnikCheck.Fibre, ``BartnikCheck.Equation,
    ``BartnikCheck.Rates.LocalJet, ``BartnikCheck.Patch, ``BartnikCheck.TailEstimates,
    ``BartnikCheck.Readout, ``BartnikCheck.AnalyticData, ``BartnikCheck.Experiments,
    ``BartnikCheck.Excursion, ``BartnikCheck.FinitePath, ``BartnikCheck.Launch,
    ``BartnikCheck.Shooting, ``BartnikCheck.Tracked, ``BartnikCheck.Geometry.AtBottom,
    ``BartnikCheck.ReturnArc, ``BartnikCheck.Down, ``BartnikCheck.flight,
    ``BartnikCheck.Rates.SmallBox, ``BartnikCheck.JetBox]
  for _ in [:25000] do
    let n :: ns := queue | break
    queue := ns
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then throwError "unexpected input {n}"
    let some ci := env.find? n | throwError "missing {n}"
    IO.println n
    if let .inductInfo v := ci then
      queue := v.ctors ++ queue
    for k in ci.getUsedConstantsAsSet do
      if (`BartnikCheck).isPrefixOf k then
        queue := k :: queue
  unless queue.isEmpty do throwError "input traversal incomplete"
  for n in [``BartnikCheck.Tube.mk, ``BartnikCheck.Alternatives.mk,
      ``BartnikCheck.CutTest.mk, ``BartnikCheck.Forms.mk, ``BartnikCheck.WeakMean,
      ``BartnikCheck.OriginData.mk, ``BartnikCheck.Initial.mk, ``BartnikCheck.Sections.mk,
      ``BartnikCheck.CylinderLaw.mk, ``BartnikCheck.Bilateral.mk, ``BartnikCheck.OneSide.mk,
      ``BartnikCheck.StripTrace.mk, ``BartnikCheck.ScalarFlow.mk, ``BartnikCheck.Signs.mk,
      ``BartnikCheck.DualDensity.mk, ``BartnikCheck.Windows.mk] do
    unless seen.contains n do throwError "input was not expanded: {n}"
  IO.println "maximizing_pair constructor traversal passed"
