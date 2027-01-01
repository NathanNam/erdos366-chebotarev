import BQ78Product
import BQ78Norm

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset

def lengths (s : Finset (FinPlace E)) (H p b r : ℕ) (v : ↥s) :=
  b*(v.val.e*power H v.val) + if v.val.resPrime.val = p then r else 0

def total (E : Type) [Field E] [NumberField E] (H p b r : ℕ) :=
  H ^ (Module.finrank ℤ (𝓞 E)*b) * p ^ (Module.finrank ℤ (𝓞 E)*r)

theorem factor_size (H p b r : ℕ) (v : FinPlace E) :
    (v.resPrime.val ^ v.f) ^ (b*(v.e*power H v) + if v.resPrime.val = p then r else 0) =
      ((v.resPrime.val ^ power H v)^v.deg)^b *
        (v.resPrime.val ^ v.f) ^ (if v.resPrime.val = p then r else 0) := by
  rw [pow_add]
  congr 1
  simp only [← pow_mul,FinPlace.deg]
  congr 1
  ring

theorem digit_card (s : Finset (FinPlace E)) {H p b : ℕ}
    (hb : 0 < b) (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ)
    (hH : 0 < H) (cover : Covers s H) (hp : p.Prime) (over : AboveAll s p)
    (split : Split E p) (r : ℕ) :
    Nat.card (Batch (localData (actual s hb δ h)) (lengths s H p b r)) =
      total E H p b r := by
  rw [batch_card]
  change (∏ v : ↥s, Nat.card (IsLocalRing.ResidueField (IntegersAt v.val)) ^
    (b*(v.val.e*power H v.val) + if v.val.resPrime.val = p then r else 0)) = _
  rw [prod_coe_sort s (fun v : FinPlace E =>
    Nat.card (IsLocalRing.ResidueField (IntegersAt v)) ^
      (b*(v.e*power H v) + if v.resPrime.val = p then r else 0))]
  simp_rw [local_size,factor_size]
  rw [prod_mul_distrib,prod_pow,scalar_index s H hH cover,prefix_index s p r hp over split,
    ← pow_mul,total]

abbrev Index (E V : Type) [Field E] [NumberField E] (H p b r : ℕ) :=
  (Fin b → Res E H) × (V → Fin r → ZMod p)

theorem index_card (V : Type) [Fintype V] (degree : Fintype.card V = Module.finrank ℤ (𝓞 E))
    (H p b r : ℕ) [Fact p.Prime] :
    Nat.card (Index E V H p b r) = total E H p b r := by
  have res : Nat.card (Res E H) = H ^ Module.finrank ℤ (𝓞 E) :=
    Ideal.absNorm_span_natCast (S := 𝓞 E) H
  simp only [Index,Nat.card_prod,Nat.card_fun,res,Nat.card_eq_fintype_card (α := V),degree,
    Nat.card_eq_fintype_card (α := ZMod p),ZMod.card,Nat.card_fin,total,← pow_mul,
    mul_comm r]

end
end Erdos366.BatchGate
