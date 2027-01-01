import SK620End
import SK586End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

theorem system621 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ sys : WindowPrice.System K, paired sys ∧ validPaired sys ∧
    ∀ {I X : Type} [Fintype I] [Fintype X] [Nonempty X] {A : Env X}
      (o : I) (p : InfinitePlace K → Fin 2 → Equiv.Perm I) (B : Test K A) (W : Fin 2 × I → Win K A) (β : Fin 2 × I → Band)
      (H : Fin 2 × I → ℝ) (F : Finset (FinPlace K)) (κ : ℝ) (μ : I → ℝ)
      (g : Fin 2 × I → Gal(K/ℚ)) (f : I → X → K)
      (q t m n y : I → ℝ), B.Taps → 0 < κ → (∀ k, 0 < μ k) →
      (∀ v s, (W (turn580 (p v) (partner536 s))).cut.I ≤ (W (turn580 (p v) s)).cut.J) →
      (∀ s, (W s).d = 1) → (∀ i k, (W (i,k)).cut.I.mass = μ k) →
      (∀ i k x, ((W (i,k)).x x : K) = g (i,k) (f k x)) →
      (∀ v i k, μ (p v i k) = μ k) →
      (∀ v i k, f (p v i k) = f k) →
      (∀ v k, g (1,p v 1 k) = partner v.embedding (g (0,p v 0 k))) →
      (∀ v i k, β (i,p v i k) = β (i,k)) →
      (∀ v i k, y (p v i k) = y k) →
      (∀ z, Sensor.ratio (β z) = Sensor.ratio (β (0,o))) →
      (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ i, μ k / (β (i,k)).lo = c * (μ o / (β (i,o)).lo)) →
      (∀ k, (κ/(β (0,k)).hi,κ/(β (0,k)).lo) = (q k,q k+m k)) →
      (∀ k, (κ/(β (1,k)).hi,κ/(β (1,k)).lo) = (t k,t k+n k)) →
      (∀ k, 1 ≤ y k) →
      (∀ k, 1 - Sensor.ratio (β (0,o)) ≤ 3 * Sensor.ratio (β (0,o)) * y k) →
      (∀ i, ∑ k, μ k / (β (i,k)).lo *
          ((𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f k x)‖^2+1))/(y k)^2) ≤
        ∑ k, μ k / (β (i,k)).lo) →
      let T := B + ∑ i, Test.win (W i) (β i) (H i)
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
        ∑ k, μ k * target286 True (q k) (t k) (m k) (n k) (y k) := by
  obtain ⟨D⟩ := pairData181
  obtain ⟨_,Z,v₀,sys,hp,hv,hw,hr,hwarm,_⟩ := shared196 D K
  refine ⟨sys,hp,hv,?_⟩
  intro I X _ _ _ A o p B W β H F κ μ g f q t m n y ht hk hμ hcut hd hmass hx hperm hdata hlabel hβ hfix he hpw hz hw' hy hroom hcap
  have hc (φ : K →+* ℂ) (k : I) (x : X) :
      φ ((W (1,p (InfinitePlace.mk φ) 1 k)).x x : K) =
        conj (φ ((W (0,p (InfinitePlace.mk φ) 0 k)).x x : K)) := by
    have hc' := hlabel (InfinitePlace.mk φ) k
    rw [label514] at hc'
    rw [hx,hx,hdata,hdata,hc',partner_spec,ComplexEmbedding.conjugate_coe_eq]
  have hwt (v) (s : Fin 2 × I) :
      (W (turn580 (p v) s)).cut.I.mass / (β (turn580 (p v) s)).lo =
        (W s).cut.I.mass / (β s).lo := by
    rcases s with ⟨i,k⟩
    change (W (i,p v i k)).cut.I.mass / (β (i,p v i k)).lo = (W (i,k)).cut.I.mass / (β (i,k)).lo
    rw [hmass,hmass,hperm,hβ]
  have heq (i k) :
      (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W (i,k)).x x : K)‖^2+1)) =
       𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f k x)‖^2+1) := by
    simp only [hx,expect_add_distrib,Fintype.expect_const]
    congr 1
    conv_lhs => rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    exact Emb.expect_comp (g (i,k)).toRingHom (fun φ : K →+* ℂ => ‖φ (f k x)‖^2)
  have h := arbitrary620 D o p Z v₀ F hk hw sys hr hwarm B W β H hcut hwt hd hc he
    (fun k => by simp only [hmass]; exact hpw k) y hy hfix hroom
    (fun i => by simp only [hmass,heq]; exact hcap i) ht
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hmass,hmass,← he (0,k)]
  exact units514 hk (hμ k) _ _ _ ((he (1,k)).trans (he (0,k)).symm) (hz k) (hw' k) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.system621
