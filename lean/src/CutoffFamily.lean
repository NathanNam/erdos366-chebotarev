import CutoffChoice

/-! One degree and one cover mark. The family and approximation data
are assumptions. The mesh may change at every truncation. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

/-- Source-shaped rows use repeated bits and the remaining small-share leaves.
The three energy limits are for this fixed degree and these fixed depths.
The bounds on residue and archimedean cost can be upper limits. -/
def CutoffFamily (x y : K) (C B W H : ℝ) (p q z m j M k n : ℕ) : Prop :=
  ∃ (P S : Type) (_ : Fintype P) (_ : Fintype S) (r t : ℕ)
    (D : ℕ → Inputs x y P S (Leaves r t) n)
    (s : P → Aut K → ℝ → Prop) (b : ℕ → Marks K P (Fin (2^t))) (w : P → ℝ),
    Fintype.card P ≤ p*n ∧ Fintype.card (Leaves r t) ≤ q*n ∧ copies r ≤ z*n ∧
    (∀ i, w i ≤ W * Module.finrank ℚ K) ∧
    (∀ l, (D l).depth = depth r t) ∧ (∀ l, (D l).marked = marks s (b l)) ∧
    (∀ i, Tendsto (fun l => (D l).mesh.value (bit (s i))) atTop (𝓝 (w i))) ∧
    (∀ i a, Tendsto (fun l => (D l).mesh.value (indicator (b l) i a)) atTop (𝓝 0)) ∧
    (∀ i, Tendsto (fun l => (D l).mesh.value (combined r (bit (s i)) (counts (b l) i))) atTop
      (𝓝 ((copies r:ℝ)^2 * w i))) ∧
    (∀ᶠ l in atTop, 1 ≤ (D l).mesh.z 0) ∧
    (∀ N : ℕ, ∃ l ≥ N, Approximable (D l) H m) ∧
    Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate B j k n) (cubic K n) ∧
    Under (fun l => archError (D l).build.data (target K n))
      (archRate C j M n) (cubic K n)

variable {p q z : ℕ} {W : ℝ}

theorem family_ideal (hn : 0 < n) (hW : 0 ≤ W)
    (h : CutoffFamily x y C B W H p q z m j M k n) (hη : 0 < η) :
    IdealBounds x y C B (curve p z W) ((p:ℝ)*q) H m j M k n η := by
  obtain ⟨P,S,fp,fs,r,t,D,s,b,w,hp,hq,hz,hi,hd,hm,h₁,h₂,h₃,hu,ha,hr,hc⟩ := h
  have hb := row_budget hn hη hp hz hW w hi D s b hd hm h₁ h₂ h₃
  obtain ⟨l,_,hl⟩ := common_cutoff D hη hp hq hu ha hb hr hc 0
  exact atCost_ideal hl

theorem family_inputs (hn : 0 < n) (he : Even n) (hW : 0 ≤ W)
    (h : CutoffFamily x y C B W H p q z m j M k n) (hη : 0 < η) :
    InputBounds x y C B (curve p z W) ((p:ℝ)*q) H m j M k n η :=
  input_of_ideal hn he hη (family_ideal hn hW h hη)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms family_ideal
#print axioms family_inputs
