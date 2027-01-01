import SK927End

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
variable {D Y I : Type} [Fintype D] [Fintype Y] [Nonempty Y] {n : ℕ}
local notation "U" => Column911 D n
local notation "A₀" => Simplex901 D n → Y
set_option maxHeartbeats 8500000
set_option maxRecDepth 42000

def levelCost928 (J : D → Band) (g : Factor) (t ω κ R : ℝ) (k : Fin (n+1)) :=
  prefix919 k (fun c => ω / edge912 J g t c k.val)
    (fun c => ω / edge912 J g t c (k.val+1)) +
    ∑ z : Shell901 D k.val, ((g * scale901 J z.val).val * ω / κ) * R

theorem copies928 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
    (hH : ∀ r, B r ≤ 2*H r) (hr : ∀ r, 4*B r ≤ y r) :
    ∃ Z : R → ℝ, (∀ r, 0 < Z r) ∧
    ∀ {C : Type} [Fintype C] [DecidableEq C] (τ : C → R) (m : C → ℕ),
    (∀ i, (m i : ℝ) ≤ B (τ i)) → ∀ (σ : (Σ i, Fin (m i+1)) ≃ D)
      (s : ∀ i, Spacing.Data (m i+1)) (J : D → Band) (g : Factor) (k : Fin (n+1))
      (e : U → I) (t ω κ : ℝ), 0 < t → 0 < ω → 0 < κ →
      Function.Injective (fun c : U => edge912 J g t c (k.val+1)) →
      (∀ i j, (s i).p j = κ / (J (σ ⟨i,j⟩)).lo) →
      (∀ i j, (s i).q j = κ / (J (σ ⟨i,j⟩)).hi) →
      ∀ (f : C → Y → ℂ) (v : Y → D → ℂ),
      (∀ i j a, v a (σ ⟨i,j⟩) = (s i).x (f i a) j) →
      let l := fun c : U => edge912 J g t c k.val
      let h := fun c : U => edge912 J g t c (k.val+1)
      feasible918 e l h (fun c => ω / l c) (fun c => ω / h c) (sample927 v k)
        (levelCost928 J g t ω κ (∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i))
          (rmean (fun a => ‖f i a‖^2))) k) := by
  obtain ⟨Z,hZ,h⟩ := matrix920 (n:=n) (D:=D) (I:=I) (X:=A₀) hy hb hH hr
  refine ⟨Z,hZ,?_⟩
  intro C _ _ τ m hm σ s J g k e t ω κ ht hω hk hi hp hq f v hv
  have he := h τ m hm σ s J g k e t ω κ ht hω hk hi hp hq
    (fun z i a => f i (a (lift917 k z))) (sample927 v k) (zero927 v k)
    (fun z i j a => (copy927 v k z (σ ⟨i,j⟩) a).trans (hv i j _))
  simp only [moment927] at he
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levelCost928
#print axioms Erdos366.Skeleton.Neutral.copies928
