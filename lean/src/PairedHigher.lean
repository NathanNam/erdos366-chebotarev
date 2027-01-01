import PairedHeight

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

theorem tier7 : Tier 7 (fun b => if b then 0.61203 else 0.29768) 0.01365250 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound7 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 7 (n+1)) :
    n+1 < 2^251 :=
  tier7.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier8 : Tier 8 (fun b => if b then 0.61522 else 0.30010) 0.01435375 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound8 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 8 (n+1)) :
    n+1 < 2^246 :=
  tier8.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier9 : Tier 9 (fun b => if b then 0.61740 else 0.30176) 0.01483375 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound9 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 9 (n+1)) :
    n+1 < 2^242 :=
  tier9.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier10 : Tier 10 (fun b => if b then 0.61896 else 0.30294) 0.01517625 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound10 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 10 (n+1)) :
    n+1 < 2^239 :=
  tier10.ceiling (by decide) (by norm_num) (by norm_num) hf hg

end
end Paired366
open Paired366
#print axioms Paired366.tier7
#print axioms Paired366.bound7
#print axioms Paired366.tier8
#print axioms Paired366.bound8
#print axioms Paired366.tier9
#print axioms Paired366.bound9
#print axioms Paired366.tier10
#print axioms Paired366.bound10
