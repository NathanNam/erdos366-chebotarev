import PairedHeight

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

theorem tier11 : Tier 11 (fun b => if b then 0.62012 else 0.30382) 0.01543125 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound11 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 11 (n+1)) :
    n+1 < 2^238 :=
  tier11.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier12 : Tier 12 (fun b => if b then 0.62099 else 0.30449) 0.01562375 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound12 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 12 (n+1)) :
    n+1 < 2^236 :=
  tier12.ceiling (by decide) (by norm_num) (by norm_num) hf hg

theorem tier13 : Tier 13 (fun b => if b then 0.62167 else 0.30500) 0.01577250 := by
  refine ⟨by decide,by norm_num,by norm_num,?_⟩
  intro b
  cases b <;> simp [score,weightLog] <;> beal_num

theorem bound13 {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 13 (n+1)) :
    n+1 < 2^235 :=
  tier13.ceiling (by decide) (by norm_num) (by norm_num) hf hg

end
end Paired366
open Paired366
#print axioms Paired366.tier11
#print axioms Paired366.bound11
#print axioms Paired366.tier12
#print axioms Paired366.bound12
#print axioms Paired366.tier13
#print axioms Paired366.bound13
