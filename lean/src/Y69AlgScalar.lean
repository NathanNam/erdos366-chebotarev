import Y69AlgExact
import Y69AlgFree
import U68Length

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets

open Erdos366.Jets

/-- Kernel computation for a specified multiplier, so we retain the
same multiplier when the cutoff is lowered. -/
theorem fixed_colon {S : Type} [CommRing S] {c t d η : S} {L : ℕ}
    (hc : ∀ a : S, t ∣ c * a → t ∣ a) (he : t ∣ c^L - η*d) :
    ∀ z : S, η * z ∈ Ideal.span ({c^L,t} : Set S) ↔ z ∈ Ideal.span ({t,d} : Set S) := by
  have hr := regular_factor hc he
  obtain ⟨b,hb⟩ := he
  have h : c^L = b*t+η*d := by rw [mul_comm b,← hb,sub_add_cancel]
  intro z
  rw [Ideal.mem_span_pair,Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,hz⟩
    have hdiv : t ∣ z - u*d := by
      apply hr
      refine ⟨u*b+v,?_⟩
      rw [mul_sub,← hz,h]
      ring
    obtain ⟨y,hy⟩ := hdiv
    exact ⟨y,u,by rw [mul_comm y,← hy,sub_add_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    refine ⟨v,η*u-v*b,?_⟩
    rw [h]
    ring

variable {p : Nat.Primes} {E : Type} [Field E] {z : Tilt p} {j L : ℕ}

theorem scalar_of_refined (hz : z ≠ 0) (a : (prism p).R E) {c : ℝ}
    (h : RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (((prism p).R E) ⧸ (floorIdeal E z L ⊔ Ideal.span ({a} : Set _))) c) :
    ScalarSeries z L a (c * Real.log p.val) := by
  let S := (prism p).R E
  let J := floorIdeal E z L ⊔ Ideal.span ({a} : Set S)
  let _ : Module (prism p).A (S ⧸ J) := Module.compHom (S ⧸ J) (algebraMap (prism p).A S)
  have h' : Refined (prism p) (S ⧸ J) c := h
  have hd := (refined_sized (prism p) h').eq_length (prism p)
  have ht : cutoff p S z ∈ J :=
    (show floorIdeal E z L ≤ J from le_sup_left)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hr : Refined (prism p) (S ⧸ J) (length (prism p) (S ⧸ J)) := by
    rw [hd]
    exact h'
  have hs := series_of_refined p hz hr (by
    intro x
    change Ideal.Quotient.mk J (cutoff p S z) * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht,zero_mul])
  rw [lam,hd] at hs
  exact hs

variable [NumberField E] [IsGalois ℚ E]

theorem jet_eq_cokernel (s : ℤ) (g : Fontaine.Branch p E)
    (h : floorIdeal E z L ≤ slotJet s g z j) :
    floorIdeal E z L ⊔ Ideal.span ({(slotXi (prism p) s g)^j} : Set _) = slotJet s g z j := by
  let C := Ideal.span ({(slotXi (prism p) s g)^j} : Set _)
  refine le_antisymm (sup_le h ?_) ?_
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [slotJet,jet,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨(show floorIdeal E z L ≤ floorIdeal E z L ⊔ C from le_sup_left)
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)),
        (show C ≤ floorIdeal E z L ⊔ C from le_sup_right) (Ideal.mem_span_singleton_self _)⟩

/-- The exact sequence at a single cutoff gives both needed series.
No free presentation of the image of the multiplier is assumed. -/
theorem two_series (s : ℤ) (g : Fontaine.Branch p E)
    (hz : z ≠ 0) (hf : floorIdeal E z L ≤ slotJet s g z j) (η : (prism p).R E)
    (hc : ∀ a : (prism p).R E, η * a ∈ floorIdeal E z L ↔ a ∈ slotJet s g z j) :
    ScalarSeries z L ((slotXi (prism p) s g)^j) ((j:ℝ)*nu p z) ∧
    ScalarSeries z L η (((Fintype.card (Over.Ix E):ℝ)*L - j)*nu p z) := by
  have hJ := jet_refined s g hz j
  have hη := quotient_refined (prism p) _ _ η hc hJ (master_refined E hz L)
  constructor
  · rw [nu_eq,val0_bracket,← mul_assoc]
    apply scalar_of_refined hz
    rw [jet_eq_cokernel s g hf]
    exact hJ
  · rw [nu_eq,val0_bracket,← mul_assoc,sub_mul,mul_assoc (Fintype.card (Over.Ix E) : ℝ)]
    exact scalar_of_refined hz η hη

end
end Erdos366.Cyclic
