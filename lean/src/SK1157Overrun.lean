import SK1157Mode
import SK1157Bill
import SK1157Scope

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


open Real Finset Gauss PowerPrice WindowPrice
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 78000

/-- An obstruction to the single-trial budget, uniform in the extension and
    other signals. O is the rest of the bill after removing κ/b times G₀.
    Bound its weighted sum net of denominator credits below by -L₀.
    Without this bound, a compensating negative term would have to diverge. -/
theorem overrun1157 (κ r β L₀ : ℝ) (hk : 0 < κ) (hr : 0 < r) :
    ∃ t : ℕ, 0 < t ∧ ∀ b : ℕ, t < b →
    ∀ {K F X A J : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      {I : A → Type} [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X]
      [Fintype J] [Nonempty J] (R : Rig F X I) (e : K →+* F)
      (radius : (K →+* ℂ) → Var X I → ℝ) (G₀ : (K →+* ℂ) → ℝ)
      (sign : J → Var X I → Bool) (a : A) (i : I a),
      (∀ v : InfinitePlace F, ∀ x, ‖v.embedding (R.coeff a i x)‖ = 1) →
      (∀ v : InfinitePlace F, r ≤ radius (v.embedding.comp e) (.inl ⟨a,i⟩)) →
      b^2 ≤ Nat.card X → R.trial.Arch e radius G₀ sign →
    ∀ {Λ : Type} {H D : Λ → Type} {N : Λ → ℕ}
      [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
      (W : InfinitePlace F → ∀ a, Plan692 (H a) (D a) (N a)) {n : ℕ}
      (y : Layout1106 D N (Var X I) n → ℝ) (M : ℝ),
      (∀ v : InfinitePlace F, ∀ k : Fin (Nat.card X), k.val = b*t →
        let j : Var X I := .inr (a,k)
        y (aux1106 N j) - κ ≤ state1075 y (change1076 (W v) (radius (v.embedding.comp e))) κ b M
          (some (aux1106 N j))) →
    ∀ (V : Finset (FinPlace K)) (C : ℝ) (T Δ : FinPlace K → ℝ)
      (c : ℝ) (q : FinPlace K → ℝ) (O : InfinitePlace F → ℝ),
      -L₀ ≤ (∑ v, (Place.inf v).weight * O v) - (∑ v ∈ V, v.place.weight * Δ v) →
      β < bill1157 V C T Δ c q (∑ v : InfinitePlace F, (Place.inf v).weight *
        (κ/b * G₀ (v.embedding.comp e) + O v)) := by
  let H₀ := (β + L₀ + 1)/κ
  obtain ⟨t,ht,h⟩ := impossible1157 κ r H₀ hk hr
  refine ⟨t,ht,?_⟩
  intro b hb K F X A J fK nK fF nF I fA fI fX hX fJ hJ R e radius G₀ sign a i hu hρ hsize hA
    Λ H D N fD dD W n y M hkeep V C T Δ c q O hO
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (ht.trans hb)
  have hlarge (v : InfinitePlace F) : β + L₀ + 1 ≤ κ / b * G₀ (v.embedding.comp e) := by
    have he := h b hb R v.embedding e radius G₀ sign a i (hu v) (hρ v) hsize hA (W v) y M (hkeep v)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he.le (div_pos hk hp).le)
    unfold H₀
    field_simp
  have hm : β + L₀ + 1 ≤ ∑ v : InfinitePlace F, (Place.inf v).weight *
      (κ / b * G₀ (v.embedding.comp e)) := by
    have hh := sum_le_sum (s:=univ) fun v _ =>
      mul_le_mul_of_nonneg_left (hlarge v) (Place.inf v).weight_pos.le
    rwa [← sum_mul, Place.sum_weight_inf, one_mul] at hh
  have he : 0 ≤ ∑ v ∈ V, v.place.weight * max 0 (C-T v+Δ v-(c-q v)) :=
    sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (le_max_left ..)
  unfold bill1157
  rw [show (∑ v : InfinitePlace F, (Place.inf v).weight *
      (κ/b * G₀ (v.embedding.comp e) + O v)) =
      (∑ v : InfinitePlace F, (Place.inf v).weight * (κ/b * G₀ (v.embedding.comp e))) +
      (∑ v : InfinitePlace F, (Place.inf v).weight * O v) by
        simp only [mul_add, sum_add_distrib]]
  linarith only [he,hm,hO]

theorem noBill1157 (p : Plan d G) (l : L) (g : Gal(E/ℚ)) (i₀ : ↥d.positiveMass) :
    ∃ A B : Band, B.hi < A.lo ∧ ∀ (sys : WindowPrice.System E),
      ∀ P₀, ¬oneBill1157 d P₀ (pair1157 d p l g A B) sys := by
  obtain ⟨A,B,hba,h⟩ := obstruction1157 d p l g i₀
  exact ⟨A,B,hba,fun sys P₀ hb => (h sys).1 (fromBill1157 d P₀ _ sys hb)⟩

theorem selectedBill1157 (q : ∀ G, Plan d G) (hg : geometry d q)
    (p : PairData181) (sys : WindowPrice.System E)
    (h : ∀ᶠ G in atTop, currentSeparated d (q G) → oneBill1157 d p (q G) sys) :
    ∀ᶠ G in atTop, groupedAt175 d (q G) sys := by
  filter_upwards [separated d q hg,h] with G hs hh
  exact fromBill1157 d p _ sys (hh hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.overrun1157
#print axioms Erdos366.Skeleton.Neutral.noBill1157
#print axioms Erdos366.Skeleton.Neutral.selectedBill1157
