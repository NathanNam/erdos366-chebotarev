import SK1682Past
import SK1615Choice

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


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
omit [IsGalois ℚ E]

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)

variable {I : Type} [Fintype I] (ι : I → Alphabet d)

def span1682 (z : Fin q.p.A × I) (σ : E →+* ℂ) :=
  F + Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
    pastDepth1682 d p₀ t q z.1 σ

theorem identity1682 (hm : ∀ a b, q.p.mix a b =
      ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    (ρ : I ≃ Fin (Fintype.card I)) (z : Fin q.p.A × I) (σ : E →+* ℂ) :
    let D := ident1615 E I
    let k := fun y : Fin q.p.A × I => (key1656 d p₀ t q y.1, ρ y.2)
    let B := fun y x : Fin q.p.A × I => q.p.mix y.1 x.1 * D y.2 x.2
    ∃ (c v : Fin q.p.A × I → ℂ),
      (∀ y, c y ≠ 0 → k y < k z) ∧
      (∀ x, σ (B z x : E) = (∑ y, c y * σ (B y x : E)) + v x) ∧
      (∑ x, ‖v x‖^2 * (scale1557 d p₀ t q F (x.1,ι x.2))^2) ≤
        Real.exp (span1682 d p₀ t q F ι z σ)^2 := by
  intro D k B
  let u := factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)
  have hu : 0 < u := (oneScale1557 d _ _ _).1
  obtain ⟨c,v,supp,eq,cost⟩ := predict1682 d p₀ t q (F + Real.log u) hm z.1 σ
  refine ⟨fun y => if z.2 = y.2 then c y.1 else 0,
    fun x => if z.2 = x.2 then v x.1 else 0,?_,?_,?_⟩
  · rintro ⟨β,i⟩ hi
    by_cases e : z.2 = i
    · subst i
      have hh := supp β (by simpa using hi)
      exact ⟨⟨hh.le,le_rfl⟩,fun h => hh.not_ge h.1⟩
    exact (hi (ite_eq_right e)).elim
  · rintro ⟨β,i⟩
    rw [Fintype.sum_prod_type]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases he : z.2 = i
    · subst i
      simpa only [B,D,ident1615,Matrix.one_apply,ite_true,mul_one] using eq β
    · simp [B,D,ident1615,Matrix.one_apply,he]
  · have he (β : Fin q.p.A) : scale1557 d p₀ t q F (β,ι z.2) =
        Real.exp (F + Real.log u) * pastScale1682 d p₀ t q β := by
      unfold scale1557 slots1557
      rw [Fintype.prod_sum_type,Fintype.prod_unique (fun _ : Unit => _),Real.exp_add,
        Real.exp_log hu,mul_assoc,mul_comm u]
      rfl
    rw [Fintype.sum_prod_type]
    simp only [apply_ite norm,norm_zero,ite_pow,ite_mul,zero_pow (by decide : 2 ≠ 0),
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,he]
    exact cost

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.span1682
#print axioms Erdos366.Skeleton.Neutral.identity1682
