import SK253Realize
import SK252End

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω

/-- The exact signed scores of a polynomial with one rational
coefficient. It works simultaneously for all radii satisfying the
four energy requirements, all samples and all auxiliary phases. -/
theorem scores253 {T r : ℝ} [Fintype (ν[r] → Bool)] (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (he : ∀ i k x, F.val.toRingHom (R.coeff i k x) =
      (P.rig ι₀ 1 T true r).coeff i k x)
    (hi : (P.win 0).d = 1) (hj : (P.win 1).d = 1)
    (hpi : Fintype.card (P.Piece 0) = 1) (hpj : Fintype.card (P.Piece 1) = 1)
    (hp : P.page 0 0 = P.page 1 0)
    (τ : Ω →+* ℂ)
    (hc : ∀ z, τ (ι₀ ((P.win 1).x z : K)) = star (τ (ι₀ ((P.win 0).x z : K))))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let d := H*W/((H+m)*(H+n))
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∀ C : Fin 2 → ℝ, ∀ z : Option ν[r] → ℂ,
      ‖z none‖ ≤ Real.exp (-M) →
      let U := amp252 C z 0
      let V := amp252 C z 1
      let σ := τ.comp F.val.toRingHom
      (∀ k, ‖U (0,k)‖^2 = m*A/y^2) → (∀ k, ‖V (0,k)‖^2 = n*B/y^2) →
      (∀ k, ‖U (1,some k)‖^2 = q*d) → (∀ k, ‖V (1,some k)‖^2 = t*d) →
      ‖center252 (0,none) (0,none) (p:F) C σ z‖ < 1 ∧
      ∀ x : P.Assign r, let a := τ (ι₀ ((P.win 0).x (x.1 (P.page 0 0)) : K))
      (𝔼 e, score252 R C (0,none) (0,none) (p:F) σ z x e)/2 -
        (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) := by
  intro h H W A B d
  obtain ⟨p,hpos,hh⟩ := realize253 hq ht hm hn hy
  refine ⟨p,hpos,?_⟩
  filter_upwards [hh] with M hM
  intro C z hz U V σ hU hV hU' hV'
  let c := center252 (0,none) (0,none) (p:F) C σ z
  have ec : c = (1-z none)*(p:ℂ)*U (0,none)*V (0,none) := by
    unfold c center252
    rw [map_ratCast]
  have hnorm : ‖c‖ < 1 := ec.symm ▸
    (hM _ hz _ _ 0 (hU none) (hV none)).1
  refine ⟨hnorm,?_⟩
  intro x a
  have h₁ := descend252 P F R he C τ z x 0
  have h₂ := descend252 P F R he C τ z x 1
  rw [phaseMean252 R C _ _ _ σ z x hnorm]
  change ((∑ k, ‖vector252 R C σ z x 0 k‖^2) + (∑ k, ‖vector252 R C σ z x 1 k‖^2) -
    2 * (star c * vector252 R C σ z x 0 (0,none) * vector252 R C σ z x 1 (0,none)).re) /
    (1-‖c‖^2) / 2 - _ + _ - _ < _
  unfold σ
  rw [h₁,h₂,signal244,signal244,← hp,hc,ec]
  apply (hM _ hz _ _ a (hU none) (hV none)).2
  rw [diagonal244 P τ r 0 U x hi hpi (hU none) (fun k => hU (some k)) hU',
      diagonal244 P τ r 1 V x hj hpj (hV none) (fun k => hV (some k)) hV',← hp,hc,norm_star]
  change m*A/y^2*(‖a‖^2+1) + q*d + (n*B/y^2*(‖a‖^2+1) + t*d) ≤
    (m*A+n*B)*((‖a‖^2+1)/y^2) + (q+t)*d
  exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scores253
