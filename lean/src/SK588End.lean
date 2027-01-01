import SK586End
import SK587End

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
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000

theorem orbit588 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ sys : WindowPrice.System K, paired sys ∧ validPaired sys ∧
    ∀ {J X : Type} [Fintype J] [Nonempty J] [Fintype X] [Nonempty X] {A : Env X}
      (S : Gal(K/ℚ) → Prop)
      (B : Test K A) (W : Gal(K/ℚ) × J → Win K A) (β : Fin 2 → Band)
      (H : Gal(K/ℚ) × J → ℝ) (F : Finset (FinPlace K)) (κ : ℝ) (μ : J → ℝ)
      (f : J → X → K) (q t m n y : ℝ),
      (∀ (φ : K →+* ℂ) g, S (partner φ g) ↔ ¬ S g) →
      B.Taps → 0 < κ → (∀ j, 0 < μ j) →
      (∀ (v : InfinitePlace K) g j, (W (partner v.embedding g,j)).cut.I ≤ (W (g,j)).cut.J) →
      (∀ s, (W s).d = 1) → (∀ g j, (W (g,j)).cut.I.mass = μ j) →
      (∀ g j x, ((W (g,j)).x x : K) = g (f j x)) →
      Sensor.ratio (β 1) = Sensor.ratio (β 0) →
      (κ/(β 0).hi,κ/(β 0).lo) = (q,q+m) →
      (κ/(β 1).hi,κ/(β 1).lo) = (t,t+n) →
      1 ≤ y →
      (∑ j, μ j * (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f j x)‖^2+1))) ≤
        (∑ j, μ j)*y^2 →
      let T := B + ∑ z, Test.win (W z) (β (if S z.1 then 0 else 1)) (H z)
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
        (Fintype.card Gal(K/ℚ) : ℝ)/2 * (∑ j, μ j * target286 True q t m n y) := by
  obtain ⟨sys,hp,hv,h⟩ := system586 K
  refine ⟨sys,hp,hv,?_⟩
  intro J X _ _ _ _ A S B W β H F κ μ f q t m n y hs ht hk hμ hc hd hmass hx he hz hw hy hcap
  let τ : K →+* ℂ := Classical.ofNonempty
  let I := {g : Gal(K/ℚ) // S g}
  let z := index587 S hs τ J
  let p := perm587 S hs τ J
  have hI : Nonempty I := by
    obtain ⟨a, _⟩ := (cover581 S hs τ).surjective 1
    exact ⟨a.2⟩
  have hw' (v s) :
      (W (z (turn580 (p v) (partner536 s)))).cut.I ≤ (W (z (turn580 (p v) s))).cut.J := by
    unfold z p
    rw [pairedIndex587]
    exact hc v _ _
  have hsum : (∑ ij : I × J, μ ij.2 * (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (f ij.2 x)‖^2+1))) ≤
      (∑ ij : I × J, μ ij.2)*y^2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_mul]
    exact sum_le_sum fun _ _ => hcap
  have hh := h (Classical.ofNonempty : I × J) p B (W ∘ z) β (H ∘ z) F κ
    (fun ij => μ ij.2) (fun s => (z s).1) (fun ij => f ij.2)
    q t m n y ht hk (fun ij => hμ ij.2) hw' (fun s => hd _) (fun i k => hmass _ _)
    (fun i k x => hx _ _ _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun v k => match581 S hs τ v k.1) he hz hw hy hsum
  have hsums : (∑ s, Test.win ((W ∘ z) s) (β s.1) ((H ∘ z) s)) =
      ∑ z, Test.win (W z) (β (if S z.1 then 0 else 1)) (H z) := by
    refine Fintype.sum_equiv z _ _ fun s => ?_
    have es : (if S (z s).1 then (0:Fin 2) else 1) = s.1 := side587 S hs τ _ _
    rw [es]
    rfl
  dsimp only at hh ⊢
  have hmul : (∑ k : I × J, μ k.2 * target286 True q t m n y) =
      (Fintype.card I : ℝ) * (∑ j : J, μ j * target286 True q t m n y) := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : I, ∑ j : J, μ j * target286 True q t m n y) = _
    rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  rw [hsums,hmul] at hh
  have ec : (Fintype.card Gal(K/ℚ) : ℝ)/2 = (Fintype.card I : ℝ) := by
    rw [← count587 S hs τ]
    push_cast
    ring
  rw [ec]
  exact hh


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbit588
