import PairedHeight

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

theorem tier5 : Tier 5 (fun b => if b then 0.59887 else 0.28768) 0.01075750 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound5 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 5 (n+1)) :
    n+1 < 2^278 :=
  tier5.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier6 : Tier 6 (fun b => if b then 0.60710 else 0.29393) 0.01256750 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound6 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 6 (n+1)) :
    n+1 < 2^261 :=
  tier6.ceiling (by decide) (by norm_num) (by norm_num) hf hg

end
end Paired366
open Paired366
#print axioms Paired366.tier5
#print axioms Paired366.bound5
#print axioms Paired366.tier6
#print axioms Paired366.bound6
