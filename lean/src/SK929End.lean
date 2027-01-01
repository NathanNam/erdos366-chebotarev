import SK928End
import SK926End
import SK925End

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


open Real Finset Sensor WindowPrice Erdos366.Chain Erdos366.Noise Erdos366.Register
variable {D Y : Type} [Fintype D] [Fintype Y] [Nonempty Y] {n : ℕ}
local notation "U" => Column911 D n
local notation "I₀" => U ⊕ (Fin (n+1) × U)
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

theorem bill929 (J : D → Band) (g : Factor) (t ω κ R : ℝ) :
    (∑ k : Fin (n+1), levelCost928 J g t ω κ R k) =
      extras914 J g n (fun _ => ω) t + (volume926 n J g * ω / κ) * R := by
  simp only [levelCost928,sum_add_distrib]
  exact congrArg₂ (· + ·) (fees919 (n:=n) J g t (fun _ => ω)) (rates926 n J g ω κ R)

theorem assembled929 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
    (hH : ∀ r, B r ≤ 2*H r) (hr : ∀ r, 4*B r ≤ y r) :
    ∃ Z : R → ℝ, (∀ r, 0 < Z r) ∧
    ∀ {C : Type} [Fintype C] [DecidableEq C] (τ : C → R) (m : C → ℕ),
    (∀ i, (m i : ℝ) ≤ B (τ i)) → ∀ (σ : (Σ i, Fin (m i+1)) ≃ D)
      (s : ∀ i, Spacing.Data (m i+1)) (J : D → Band) (g : Factor) (t ω κ α : ℝ), 0 < t → 0 < ω → 0 < κ →
      (∀ k : Fin (n+2), Function.Injective (fun c : U => edge912 J g t c k.val)) →
      (∀ i j, (s i).p j = κ / (J (σ ⟨i,j⟩)).lo) →
      (∀ i j, (s i).q j = κ / (J (σ ⟨i,j⟩)).hi) →
      ∀ (f : C → Y → ℂ) (v : Y → D → ℂ),
      (∀ i j a, v a (σ ⟨i,j⟩) = (s i).x (f i a) j) →
      let l := fun j (c : U) => edge912 J g t c j
      let p := fun j (c : U) => ω / l j c
      ∃ W : Plan692 I₀ U (n+1), W.e = Sum.inl ∧ W.l = l 0 ∧ W.p = p (n+1) ∧ W.μ = 0 ∧
        (∀ j : Fin W.bs.length, (W.bs.get j).l = l (j.val+1)) ∧
        (∀ i, (exp (W.ρ (W.e i)) : ℂ) =
          (exp (middle923 p α i) : ℂ) * inlet (tail W.p) W.bs i i) ∧
        net923 p α (backward925 (sample927 (n:=n) v)) W.labels W.ρ ≤
          (g.val * ((∑ i, ω / (J i).hi) * shellMass901 J n)) * (1-eulerMascheroniConstant)/2 +
          (∑ i, p 0 i)*exp (-2*α)/2 + (extras914 J g n (fun _ => ω) t +
          (volume926 n J g * ω / κ) * ∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i))
            (rmean (fun a => ‖f i a‖^2))) := by
  obtain ⟨Z,hZ,h⟩ := copies928 (n:=n) (D:=D) (I:=I₀) (Y:=Y) hy hb hH hr
  refine ⟨Z,hZ,?_⟩
  intro C _ _ τ m hm σ s J g t ω κ α ht hω hk hi hp hq f v hv l p
  have pos (j : ℕ) (c : U) : 0 < p j c := div_pos hω (pos912 J g ht.le c j)
  let r := ∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i)) (rmean (fun a => ‖f i a‖^2))
  obtain ⟨W,we,wl,wp,wm,wo,wn,wc⟩ :=
    build925 p l α (sample927 (n:=n) v) (pos 0) (pos (n+1)) (hi 0)
      (levelCost928 J g t ω κ r) (fun k =>
        h τ m hm σ s J g k _ t ω κ ht hω hk (hi k.succ) hp hq f v hv)
  refine ⟨W,we,wl,wp,wm,wo,wn,?_⟩
  have he : (∑ c : U, p (n+1) c) = _ := final926 n J g ω t
  rw [he,bill929] at wc
  exact wc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bill929
#print axioms Erdos366.Skeleton.Neutral.assembled929
