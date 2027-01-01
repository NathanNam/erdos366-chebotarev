import SK585End
import SK560End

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

theorem system586 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ sys : WindowPrice.System K, paired sys ∧ validPaired sys ∧
    ∀ {I X : Type} [Fintype I] [Fintype X] [Nonempty X] {A : Env X}
      (_o : I) (p : InfinitePlace K → Fin 2 → Equiv.Perm I) (B : Test K A) (W : Fin 2 × I → Win K A) (β : Fin 2 → Band)
      (H : Fin 2 × I → ℝ) (F : Finset (FinPlace K)) (κ : ℝ) (μ : I → ℝ)
      (g : Fin 2 × I → Gal(K/ℚ)) (f : I → X → K)
      (q t m n y : ℝ), B.Taps → 0 < κ → (∀ k, 0 < μ k) →
      (∀ v s, (W (turn580 (p v) (partner536 s))).cut.I ≤ (W (turn580 (p v) s)).cut.J) →
      (∀ s, (W s).d = 1) → (∀ i k, (W (i,k)).cut.I.mass = μ k) →
      (∀ i k x, ((W (i,k)).x x : K) = g (i,k) (f k x)) →
      (∀ v i k, μ (p v i k) = μ k) →
      (∀ v i k, f (p v i k) = f k) →
      (∀ v k, g (1,p v 1 k) = partner v.embedding (g (0,p v 0 k))) →
      Sensor.ratio (β 1) = Sensor.ratio (β 0) →
      (κ/(β 0).hi,κ/(β 0).lo) = (q,q+m) →
      (κ/(β 1).hi,κ/(β 1).lo) = (t,t+n) →
      1 ≤ y →
      (∑ k, μ k * (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f k x)‖^2+1))) ≤
        (∑ k, μ k)*y^2 →
      let T := B + ∑ i, Test.win (W i) (β i.1) (H i)
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
        ∑ k, μ k * target286 True q t m n y := by
  obtain ⟨D⟩ := pairData181
  obtain ⟨_,Z,v₀,sys,hp,hv,hw,hr,hwarm,_⟩ := shared196 D K
  refine ⟨sys,hp,hv,?_⟩
  intro I X _ _ _ A o p B W β H F κ μ g f q t m n y ht hk hμ hcut hd hmass hx hperm hdata hlabel he hz hw' hy hcap
  have hc (φ : K →+* ℂ) (k : I) (_ : True) (x : X) :
      φ ((W (1,p (InfinitePlace.mk φ) 1 k)).x x : K) =
        conj (φ ((W (0,p (InfinitePlace.mk φ) 0 k)).x x : K)) := by
    have hc' := hlabel (InfinitePlace.mk φ) k
    rw [label514] at hc'
    rw [hx,hx,hdata,hdata,hc',partner_spec,ComplexEmbedding.conjugate_coe_eq]
  have hwt (v) (s : Fin 2 × I) :
      (W (turn580 (p v) s)).cut.I.mass / (β (turn580 (p v) s).1).lo =
        (W s).cut.I.mass / (β s.1).lo := by
    rcases s with ⟨i,k⟩
    change (W (i,p v i k)).cut.I.mass / (β i).lo = (W (i,k)).cut.I.mass / (β i).lo
    rw [hmass,hmass,hperm]
  have heq (i k) :
      (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W (i,k)).x x : K)‖^2+1)) =
       𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f k x)‖^2+1) := by
    simp only [hx,expect_add_distrib,Fintype.expect_const]
    congr 1
    conv_lhs => rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    exact Emb.expect_comp (g (i,k)).toRingHom (fun φ : K →+* ℂ => ‖φ (f k x)‖^2)
  have h₂ (i) :
      (∑ k, (W (i,k)).cut.I.mass / (β i).lo *
        (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W (i,k)).x x : K)‖^2+1))) ≤
      (∑ k, (W (i,k)).cut.I.mass / (β i).lo)*y^2 := by
    simp only [hmass,heq,div_mul_eq_mul_div,← sum_div]
    exact div_le_div_of_nonneg_right hcap (β i).pos.le
  have hpw (k) : ∃ c : ℝ, 0 < c ∧ ∀ i, (W (i,k)).cut.I.mass / (β i).lo =
      c * ((W (i,o)).cut.I.mass / (β i).lo) := by
    refine ⟨μ k / μ o, div_pos (hμ k) (hμ o), fun i => ?_⟩
    rw [hmass,hmass,← mul_div_assoc,div_mul_cancel₀ _ (hμ o).ne']
  have hr' (i : Fin 2 × I) : Sensor.ratio (β i.1) = Sensor.ratio (β 0) := by
    rcases i with ⟨i,k⟩
    fin_cases i <;> first | rfl | exact he
  have h := arbitrary585 D o p Z v₀ F hk hw sys hr hwarm B W (fun i => β i.1) H
    hcut hwt hd (fun _ => True) hc hr' hpw y hy h₂ ht
  refine h.trans_eq ?_
  rw [Fintype.expect_const,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hmass,hmass]
  exact units514 hk (hμ k) _ _ _ he hz hw' _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.system586
