import SK382End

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


variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
local notation "ρ" => Units.map σ.toMonoidHom

theorem normal524 (r t : Aˣ) (x : A) :
    σ (normal381 r t x) = normal381 (ρ r) (ρ t) (σ x) := by
  rw [normal381,normal381,map_mul,← map_mul ρ r t,← map_inv ρ]
  rfl

theorem layer524 (n : ℕ) (D c C H G a b e f : A) (r s u v t : Aˣ) (z : Raw337 A) :
    map337 σ (layer381 n D c C H G a b e f r s u v t z) =
      layer381 n (σ D) (σ c) (σ C) (σ H) (σ G) (σ a) (σ b) (σ e) (σ f)
        (ρ r) (ρ s) (ρ u) (ρ v) (ρ t) (map337 σ z) := by
  unfold layer381
  rw [commute337]
  simp only [normal524,map_mul]
  rfl

variable {N : ℕ} (n : ℕ) (D : A) (c C H G : Fin N → A)
    (a b e f : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)

theorem seq524 (j : Fin (N+1)) :
    map337 σ (seq381 n D c C H G a b e f r s t j) =
      seq381 n (σ D) (σ ∘ c) (σ ∘ C) (σ ∘ H) (σ ∘ G) (σ ∘ a) (σ ∘ b) (σ ∘ e)
        (σ ∘ f) (ρ ∘ r) (ρ ∘ s) (ρ ∘ t) j := by
  induction j using Fin.reverseInduction with
  | last =>
    unfold seq381
    rw [Fin.reverseInduction_last,Fin.reverseInduction_last]
    simp only [map337,map_zero,normal524,map_one,Function.comp_apply]
  | cast i ih =>
    unfold seq381 at ih ⊢
    rw [Fin.reverseInduction_castSucc,Fin.reverseInduction_castSucc,layer524,ih]
    rfl

theorem final524 :
    map337 σ (final381 n D c C H G a b e f r s t) =
      final381 n (σ D) (σ ∘ c) (σ ∘ C) (σ ∘ H) (σ ∘ G) (σ ∘ a) (σ ∘ b) (σ ∘ e)
        (σ ∘ f) (ρ ∘ r) (ρ ∘ s) (ρ ∘ t) := by
  have h (p q : A) (z : Raw337 A) :
      map337 σ (twist337 p q z) = twist337 (σ p) (σ q) (map337 σ z) := by
    simp only [map337,twist337,map_mul]
  rw [final381,h,seq524,final381,map_mul,map_mul]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normal524
#print axioms Erdos366.Skeleton.Neutral.layer524
#print axioms Erdos366.Skeleton.Neutral.seq524
#print axioms Erdos366.Skeleton.Neutral.final524
