import SK513End
import SK514End
import SK244Rms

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


open WindowPrice Finset
open scoped ComplexConjugate BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 2000000

theorem system515 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ sys : WindowPrice.System K, paired sys ∧ validPaired sys ∧
    ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      (B : Test K A) (W : Fin 2 → Win K A) (β : Fin 2 → Band) (H : Fin 2 → ℝ)
      (F : Finset (FinPlace K)) (κ μ : ℝ) (g : Fin 2 → Gal(K/ℚ)) (f : X → K)
      (q t m n y : ℝ), B.Taps → 0 < κ → 0 < μ →
      (∀ s, (W (partner431 s)).cut.I ≤ (W s).cut.J) →
      (∀ s, (W s).d = 1) → (∀ s, (W s).cut.I.mass = μ) →
      (∀ i x, ((W i).x x : K) = g i (f x)) →
      Sensor.ratio (β 1) = Sensor.ratio (β 0) →
      (κ/(β 0).hi,κ/(β 0).lo) = (q,q+m) →
      (κ/(β 1).hi,κ/(β 1).lo) = (t,t+n) →
      1 ≤ y → (𝔼 φ : K →+* ℂ, 𝔼 x, ‖φ (g 0 (f x))‖^2) + 1 ≤ y^2 →
      let T := B + ∑ i, Test.win (W i) (β i) (H i)
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
        μ * (𝔼 φ : K →+* ℂ, target286 (g 0 = partner φ (g 1)) q t m n y) := by
  obtain ⟨D⟩ := pairData181
  obtain ⟨_,Z,v₀,sys,hp,hv,hw,hr,hwarm,_⟩ := shared196 D K
  refine ⟨sys,hp,hv,?_⟩
  intro X _ _ A B W β H F κ μ g f q t m n y ht hk hμ hcut hd hmass hx he hz hw' hy hcap
  let b := fun v : InfinitePlace K => g 0 = partner v.embedding (g 1)
  have hc (φ : K →+* ℂ) (hφ : b (InfinitePlace.mk φ)) (x : X) :
      φ ((W 1).x x : K) = conj (φ ((W 0).x x : K)) := by
    have h : g 0 = partner φ (g 1) := (label514 _ _ φ).mp hφ
    have h' : g 1 = partner φ (g 0) := by rw [h,partner_involutive]
    rw [hx,hx,h',partner_spec,ComplexEmbedding.conjugate_coe_eq]
  have h₂ (i) : (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W i).x x : K)‖^2+1)) ≤ y^2 := by
    simp only [hx,expect_add_distrib,Fintype.expect_const]
    rw [expect_comm]
    rw [expect_comm] at hcap
    simp_rw [twist244] at hcap ⊢
    exact hcap
  have hb := arbitrary513 D Z v₀ F hk hw sys hr hwarm B W β H hcut hd b hc he y hy h₂ ht
  refine hb.trans_eq ?_
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun φ _ => ?_
  unfold b
  rw [label514,hmass,hmass,units514 hk hμ _ _ _ he hz hw']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.system515
