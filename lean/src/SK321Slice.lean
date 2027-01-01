import SK316End
import SK314End
import ReflectNormalize

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.GainLink.Packet
variable {M : ℕ} (R : Slots E M) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

def grid321 (D : Mesh) (w : ℕ → ℕ) : ℝ :=
  ∑ m ∈ Finset.range D.N, (w m : ℝ) * (1/D.z m - 1/D.z (m+1))

omit [IsGalois ℚ E] in
theorem slices321 (hs : LabelProfile R (d.scalar i)) :
    ∃ w : ℕ → ℕ → ℕ, ∀ g : Gal(E/ℚ), port249 d D i σ g = w (R.label g) := by
  refine ⟨fun r => port249 d D i σ (Function.invFun R.label r),fun g => ?_⟩
  let h := Function.invFun R.label (R.label g)
  have he : R.label h = R.label g := Function.invFun_eq (f:=R.label) ⟨g,rfl⟩
  have e : R.label (g⁻¹*σ) = R.label (h⁻¹*σ) := by
    apply R.cancel g
    have hh := R.product g (h⁻¹*σ)
    rw [← he] at hh
    have h' := (hh.trans (R.product h (h⁻¹*σ)).symm).eq_of_lt_of_lt (R.lt _) (R.lt _)
    rw [mul_inv_cancel_left] at h' ⊢
    exact h'.symm
  funext m
  exact Nat.cast_injective (R:=ℝ) (hs ((D.z m+D.z (m+1))/2) _ _ e)

theorem target321 (hD : partition d D) (w : ℕ → ℕ → ℕ)
    (hw : ∀ g : Gal(E/ℚ), port249 d D i σ g = w (R.label g)) :
    (∑ r ∈ Finset.Ico 1 M, (Nat.totient M : ℝ)⁻¹ * grid321 D (w r)) =
      delta d (some i) := by
  have h : 0 < ((Reflection.fixes R).card : ℝ) :=
    Nat.cast_pos.mpr (Reflection.fixes_pos R)
  rw [← portTarget249 d D i σ hD, target249]
  change _ = (∑ g : Gal(E/ℚ), grid321 D (port249 d D i σ g)) / _
  simp only [hw]
  rw [Reflection.side_sum R (fun r => grid321 D (w r)),Reflection.degree_count R,
    ← Finset.mul_sum, Nat.totient_prime R.prime,Nat.cast_sub R.prime.one_lt.le,
    Nat.cast_one,mul_div_mul_left _ _ h.ne',div_eq_mul_inv,mul_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grid321
#print axioms Erdos366.Skeleton.Neutral.slices321
#print axioms Erdos366.Skeleton.Neutral.target321
