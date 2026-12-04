import Baroco.Logic.Tactic

open Baroco.Logic

theorem step : Entails
    [(Form.all (Form.imp (Form.atom 0 [Term.var 0]) (Form.ex (Form.atom 1 [Term.var 0, Term.var 1]))))]
    (Form.ex (Form.all (Form.imp (Form.atom 0 [Term.var 0]) (Form.atom 1 [Term.var 1, Term.var 0])))) := by
  baroco_fo

#print axioms step
