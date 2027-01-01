import SK929End
import SK913End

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

theorem initial930 (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ α : ℝ in atTop, R * exp (-2*α)/2 < ε := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (R/2)
  rw [mul_zero] at h
  obtain ⟨u,hu⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  filter_upwards [eventually_ge_atTop (u/2)] with a ha
  have h' : R/2 * exp (-(2*a)) < ε := hu (2*a) (by linarith)
  rw [neg_mul]
  linarith only [h']

theorem simplex930 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
    (hH : ∀ r, B r ≤ 2*H r) (hr : ∀ r, 4*B r ≤ y r) :
    ∃ Z : R → ℝ, (∀ r, 0 < Z r) ∧
    ∀ (J : D → Band) (g : Factor) (ω κ ε : ℝ), 0 < ω → 0 < κ → 0 < ε →
      Function.Injective (fun z : D × Simplex901 D (n+1) => (slot905 J g z.2.val z.1).lo) →
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧
        (∀ k : Fin (n+2), Function.Injective (fun c : U => edge912 J g t c k.val)) ∧
      ∀ᶠ α : ℝ in atTop,
    ∀ {C : Type} [Fintype C] [DecidableEq C] (τ : C → R) (m : C → ℕ),
    (∀ i, (m i : ℝ) ≤ B (τ i)) → ∀ (σ : (Σ i, Fin (m i+1)) ≃ D)
      (s : ∀ i, Spacing.Data (m i+1)),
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
          ε + (
          (volume926 n J g * ω / κ) * ∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i))
            (rmean (fun a => ‖f i a‖^2))) := by
  obtain ⟨Z,hZ,h⟩ := assembled929 (n:=n) (D:=D) (Y:=Y) hy hb hH hr
  refine ⟨Z,hZ,?_⟩
  intro J g ω κ ε hω hk he hs
  have he' : 0 < ε/2 := by positivity
  filter_upwards [self_mem_nhdsWithin,separate913 J g hs,
    (total914 J g n (fun _ => ω)).eventually (gt_mem_nhds he')] with t ht hi hex
  refine ⟨ht,hi,?_⟩
  filter_upwards [initial930 (∑ c : U, ω / edge912 J g t c 0) he'] with α hα
  intro C _ _ τ m hm σ s hp hq f v hv l p
  obtain ⟨W,we,wl,wp,wm,wo,wn,wc⟩ :=
    h τ m hm σ s J g t ω κ α ht hω hk hi hp hq f v hv
  refine ⟨W,we,wl,wp,wm,wo,wn,wc.trans ?_⟩
  change (∑ c : U, p 0 c) * exp (-2*α)/2 < ε/2 at hα
  change extras914 J g n (fun _ => ω) t < ε/2 at hex
  linarith only [hα,hex]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.initial930
#print axioms Erdos366.Skeleton.Neutral.simplex930
