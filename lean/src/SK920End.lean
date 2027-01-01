import SK919End
import SK883End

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


open Finset Sensor WindowPrice Erdos366.Chain Erdos366.Noise Erdos366.Register
variable {D X I : Type} [Fintype D] [Fintype X] {n : ℕ}
local notation "U" => Column911 D n
set_option maxHeartbeats 11500000
set_option maxRecDepth 46000

theorem ratios920 (k : Fin (n+1)) (J : D → Band) (g : Factor) (t : ℝ)
    (ω κ : ℝ) (hk : 0 < κ) (z : Shell901 D k.val) (i : D) :
    ω / edge912 J g t (column917 k z i) k.val =
      ((g * scale901 J z.val).val * ω / κ) * (κ / (J i).lo) ∧
    ω / edge912 J g t (column917 k z i) (k.val+1) =
      ((g * scale901 J z.val).val * ω / κ) * (κ / (J i).hi) := by
  obtain ⟨hl,hh⟩ := slots917 k z i J g t
  rw [hl,hh,start905,end905,div_div_eq_mul_div,div_div_eq_mul_div]
  have he : (g * scale901 J z.val).val = g.val * (scale901 J z.val).val := rfl
  rw [he]
  have hp := (J i).pos
  have hq := (J i).hi_pos
  constructor <;> field_simp

theorem matrix920 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
    (hH : ∀ r, B r ≤ 2*H r) (hr : ∀ r, 4*B r ≤ y r) :
    ∃ Z : R → ℝ, (∀ r, 0 < Z r) ∧
    ∀ {C : Type} [Fintype C] [DecidableEq C] (τ : C → R) (m : C → ℕ),
    (∀ i, (m i : ℝ) ≤ B (τ i)) → ∀ (σ : (Σ i, Fin (m i+1)) ≃ D)
      (s : ∀ i, Spacing.Data (m i+1)) (J : D → Band) (g : Factor) (k : Fin (n+1))
      (e : U → I) (t ω κ : ℝ), 0 < t → 0 < ω → 0 < κ →
      Function.Injective (fun c : U => edge912 J g t c (k.val+1)) →
      (∀ i j, (s i).p j = κ / (J (σ ⟨i,j⟩)).lo) →
      (∀ i j, (s i).q j = κ / (J (σ ⟨i,j⟩)).hi) →
      ∀ (f : Shell901 D k.val → C → X → ℂ) (x : X → U → ℂ),
      (∀ a (c : Missing917 D k), x a c.val = 0) →
      (∀ z i j a, x a (column917 k z (σ ⟨i,j⟩)) = (s i).x (f z i a) j) →
      let l := fun c : U => edge912 J g t c k.val
      let h := fun c : U => edge912 J g t c (k.val+1)
      let p := fun c => ω / l c
      let q := fun c => ω / h c
      feasible918 e l h p q x (prefix919 k p q + ∑ z : Shell901 D k.val,
        ((g * scale901 J z.val).val * ω / κ) * ∑ i,
          rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i)) (rmean (fun a => ‖f z i a‖^2))) := by
  obtain ⟨Z,hZ,price⟩ := varied883 (D:=D) (I:=I) (X:=X) hy hb hH hr
  refine ⟨Z,hZ,?_⟩
  intro C _ _ τ m hm σ s J g k e t ω κ ht hω hk hi hp hq f x hz hx l h p q
  have h₀ (c : U) : 0 < l c := pos912 J g ht.le c _
  have h₁ (c : U) : 0 < h c := pos912 J g ht.le c _
  have h₂ (c : U) : q c < p c := div_lt_div_of_pos_left hω (h₀ c)
    (increasing912 J g ht c k.val (Nat.le_of_lt_succ k.isLt))
  refine padded919 k e l h p q x hi h₂ hz (fun z =>
    ((g * scale901 J z.val).val * ω / κ) * ∑ i,
      rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i)) (rmean (fun a => ‖f z i a‖^2))) ?_
  intro z
  let u := column917 k z
  have hu : Function.Injective u := fun i j he => congrArg (fun c : U => c.1) he
  have ha : 0 < (g * scale901 J z.val).val * ω / κ :=
    div_pos (mul_pos (g * scale901 J z.val).property hω) hk
  obtain ⟨w,we,wg,wL,wU,wl,wc⟩ := price τ m hm σ s _ ha
    (e ∘ u) (l ∘ u) (h ∘ u) (p ∘ u) (q ∘ u) (hi.comp hu)
    (fun _ _ he => div_lt_div_of_pos_left hω (h₀ _) he)
    (fun _ _ he => div_lt_div_of_pos_left hω (h₁ _) he)
    (fun i j => (ratios920 k J g t ω κ hk z (σ ⟨i,j⟩)).1.trans (by rw [hp]))
    (fun i j => (ratios920 k J g t ω κ hk z (σ ⟨i,j⟩)).2.trans (by rw [hq]))
  exact ⟨w,we,wg,wL,wU,wl,wc (f z) (fun a => x a ∘ u) (hx z)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratios920
#print axioms Erdos366.Skeleton.Neutral.matrix920
