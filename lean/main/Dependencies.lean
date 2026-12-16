import BartnikCheck
import Lean
open Lean
run_elab
  let env ← getEnv
  let mut queue := [``BartnikCheck.maximizing_pair]
  let mut seen : NameSet := {}
  for _ in [:25000] do
    let n :: ns := queue | break
    queue := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing {n}"
    for k in ci.getUsedConstantsAsSet do
      if (`BartnikCheck).isPrefixOf k then
        queue := k :: queue
        IO.println s!"{n} {k}"
  unless queue.isEmpty do throwError "dependency traversal incomplete"
