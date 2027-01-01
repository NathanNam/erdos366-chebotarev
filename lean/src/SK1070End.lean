import SK1069End
import SK1068End
import SK930End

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

theorem joint1070 {R : Type} {y H B : R → ℝ} (hy : ∀ r, 0 < y r) (hb : ∀ r, 0 ≤ B r)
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
        (net923 p α (backward925 (sample927 (n:=n) v)) W.labels W.ρ ≤
          (g.val * ((∑ i, ω / (J i).hi) * shellMass901 J n)) * (1-eulerMascheroniConstant)/2 +
          ε + (
          (volume926 n J g * ω / κ) * ∑ i, rate822 (s i) (y (τ i)) (H (τ i)) (Z (τ i))
            (rmean (fun a => ‖f i a‖^2)))) ∧
        ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ), ¬ ComplexEmbedding.IsReal φ →
        ∀ A η : ℝ, 0 ≤ A → 0 < η →
        ∃ (run : Run692 K W φ) (Z₀ : Matrix U U (MvPolynomial I₀ K)),
          ∀ᶠ M : ℝ in atTop, fit1068 W φ (middle923 p α) A η M run Z₀ ∧
          ∀ L C' : ℝ, 0 ≤ C' → ∃ r₀ β : ℝ, 0 < r₀ ∧ 0 ≤ β ∧ L ≤ β ∧
            ∀ᶠ S : ℝ in atTop, cold1069 W φ l run κ (κ*M) r₀ β C' S := by
  obtain ⟨Z,hZ,h⟩ := simplex930 (n:=n) (D:=D) (Y:=Y) hy hb hH hr
  refine ⟨Z,hZ,?_⟩
  intro J g ω κ ε hω hk he hs
  filter_upwards [h J g ω κ ε hω hk he hs] with t ht
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with α ha
  intro C _ _ τ m hm σ s hp hq f v hv l p
  obtain ⟨W,we,wl,wp,wm,wo,wn,hw⟩ := ha τ m hm σ s hp hq f v hv
  refine ⟨W,we,wl,wp,wm,wo,wn,hw,?_⟩
  intro K _ _ φ hφ A η hA hη
  obtain ⟨run,Z₀,hz⟩ := choose1068 W φ hφ (middle923 p α) wn hA hη
  refine ⟨run,Z₀,?_⟩
  filter_upwards [hz] with M hM
  refine ⟨hM,?_⟩
  intro L C' hC
  have hinj : ∀ k : Fin W.bs.length, Function.Injective (l (k.val+1)) :=
    fun k => ht.2.1 ⟨k.val+1,by have := W.len;omega⟩
  have horder : ∀ i, StrictMono fun k : Fin (W.bs.length+1) => l k.val i := by
    intro i
    exact Fin.strictMono_iff_lt_succ.mpr fun k =>
      increasing912 J g ht.1 i k.val (by have := W.len;omega)
  exact plan1069 W φ l run wl wo hinj horder (fun k i => pos912 J g ht.1.le i k.val)
    κ (κ*M) L C' hC

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1070
