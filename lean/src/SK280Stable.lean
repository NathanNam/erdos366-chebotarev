import SK257Stable
import SK279End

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
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω

theorem descend280 {T r : ℝ} (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (he : ∀ i k x, F.val.toRingHom (R.coeff i k x) =
      (P.rig ι₀ 1 T true r).coeff i k x)
    (C : Fin 2 × I → ℝ) (τ : Ω →+* ℂ) (z : Option ν[r] → ℂ) (x : P.Assign r)
    (i : Fin 2 × I) :
    vector279 R C (τ.comp F.val.toRingHom) z x i =
      wire244 P τ r i (amp279 C z i) x := by
  funext k
  rw [vector279,RingHom.comp_apply,he]
  rfl

/-- The rational coefficient and the cutoff for the auxiliary disk are
shared by all members of the batch, before any assignment or embedding. -/
theorem stable280
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ (k : I) (φ : K →+* ℂ) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let d := H*W/((H+m)*(H+n))
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∀ (T r : ℝ) [Fintype (ν[r] → Bool)]
      (F : IntermediateField K Ω) (R : Rig F (P.Assign r) P.Term),
      (∀ i k x, F.val.toRingHom (R.coeff i k x) =
        (P.rig ι₀ 1 T true r).coeff i k x) →
      ∀ (τ : Ω →+* ℂ) (C : Fin 2 × I → ℝ) (z : Option ν[r] → ℂ),
      ‖z none‖ ≤ Real.exp (-M) →
      ∀ k : I,
      let U := amp279 C z (0,k)
      let V := amp279 C z (1,k)
      let σ := τ.comp F.val.toRingHom
      (∀ l, ‖U (0,l)‖^2 = m*A/y^2) → (∀ l, ‖V (0,l)‖^2 = n*B/y^2) →
      (∀ l, ‖U (1,some l)‖^2 = q*d) → (∀ l, ‖V (1,some l)‖^2 = t*d) →
      ‖center279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F)) C σ z k‖ < 1 ∧
      ∀ x : P.Assign r, let a := τ (ι₀ ((P.win (0,k)).x (x.1 (P.page (0,k) 0)) : K))
      value279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F)) R C σ z x k/2 -
        (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) := by
  intro h H W A B d
  obtain ⟨p,hpos,hh⟩ := realize253 hq ht hm hn hy
  refine ⟨p,hpos,?_⟩
  filter_upwards [hh] with M hM
  intro T r _ F R he τ C z hz k U V σ hU hV hU' hV'
  have hc := hc k (τ.comp ι₀)
  simp only [RingHom.comp_apply] at hc
  let c := center279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F)) C σ z k
  have ec : c = (1-z none)*(p:ℂ)*U (0,none)*V (0,none) := by
    unfold c center279
    rw [map_ratCast]
  have hnorm : ‖c‖ < 1 := ec.symm ▸
    (hM _ hz _ _ 0 (hU none) (hV none)).1
  refine ⟨hnorm,?_⟩
  intro x a
  have h₁ := descend280 P F R he C τ z x (0,k)
  have h₂ := descend280 P F R he C τ z x (1,k)
  change ((∑ l, ‖vector279 R C σ z x (0,k) l‖^2) + (∑ l, ‖vector279 R C σ z x (1,k) l‖^2) -
    2 * (star c * vector279 R C σ z x (0,k) (0,none) * vector279 R C σ z x (1,k) (0,none)).re) /
    (1-‖c‖^2) / 2 - _ + _ - _ < _
  unfold σ
  rw [h₁,h₂,signal244,signal244,← hp k,hc,ec]
  apply (hM _ hz _ _ a (hU none) (hV none)).2
  rw [diagonal244 P τ r (0,k) U x (hi k) (hpi k) (hU none) (fun l => hU (some l)) hU',
      diagonal244 P τ r (1,k) V x (hj k) (hpj k) (hV none) (fun l => hV (some l)) hV',
      ← hp k,hc,norm_star]
  change m*A/y^2*(‖a‖^2+1) + q*d + (n*B/y^2*(‖a‖^2+1) + t*d) ≤
    (m*A+n*B)*((‖a‖^2+1)/y^2) + (q+t)*d
  exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend280
#print axioms Erdos366.Skeleton.Neutral.stable280
