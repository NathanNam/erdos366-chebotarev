import SK254Pool
import SK254Target
import SK253End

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
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω

theorem rearrange254 {a b c d e f : ℝ} (ha : a - b + c - d < e + f) :
    a < e + f + b - c + d := by linarith

/-- A bound on the full sign and assignment average is fixed
before the choice of torus point. -/
theorem uniform254
    {T r : ℝ} (hr : 0 < r) [Fintype (P.Assign r)]
    [Fintype (ν[r] → Bool)] (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (he : ∀ i k x, F.val.toRingHom (R.coeff i k x) =
      (P.rig ι₀ 1 T true r).coeff i k x)
    (D : ℕ) (hD : 0 < D) (α : ℝ)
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
    let a := fun x : P.Assign r => τ (ι₀ ((P.win 0).x (x.1 (P.page 0 0)) : K))
    let f := fun x => (m+n)/2 * Real.log (1+jointConstant/y) +
      (m+n)/2 * ((‖a x‖^2+1)/y^2 - 1) +
      (h+m+n)/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
      (m * Real.log A + n * Real.log B + h * Real.log d)/2
    let σ := τ.comp F.val.toRingHom
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∃ s : ν[r] → ℝ, (∀ i k, s (.inr (i,k)) = 0) ∧
      ∀ z : Option ν[r] → ℂ,
        (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) →
        ∃ g : (ν[r] → Bool) → P.Assign r → ℝ, (∀ e x, 0 ≤ g e x + 0) ∧
          (𝔼 e, 𝔼 x, g e x) ≤ limit254 D f ∧
          ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ (twist252 σ z e)
            (wire250 R D (pairPoly252 (0,none) (0,none) (p:F)) x k)‖^2) ≤ Real.exp (2*g e x) := by
  intro h H W A B d a f σ
  have hy' := zero_lt_one.trans_le hy
  have hh : 0 < h := add_pos hq ht
  have hH : 0 < H := add_pos hh (div_pos (add_pos hm hn) (by positivity))
  have hW : 0 < W := add_pos (add_pos hH hm) hn
  have hA : 0 < A := div_pos hW (add_pos hH hm)
  have hB : 0 < B := div_pos hW (add_pos hH hn)
  have hd : 0 < d := div_pos (mul_pos hH hW) (mul_pos (add_pos hH hm) (add_pos hH hn))
  let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/D))/2
  obtain ⟨p,hpos,hp'⟩ := scores253 P F R he hi hj hpi hpj hp τ hc hq ht hm hn hy
  refine ⟨p,hpos,?_⟩
  filter_upwards [hp'] with M hM
  obtain ⟨s,hs,hs'⟩ := target254 P r α M C (div_pos (mul_pos hm hA) (pow_pos hy' 2))
    (div_pos (mul_pos hn hB) (pow_pos hy' 2)) (mul_pos hq hd) (mul_pos ht hd)
  refine ⟨s,hs,?_⟩
  intro z hz
  obtain ⟨hU,hV,hU',hV'⟩ := hs' z hz
  obtain ⟨hc',hq'⟩ := hM C z (hz none).le hU hV hU' hV'
  obtain ⟨g,hg,hm',hg'⟩ := paired252 P hr R D hD (0,none) (0,none) (p:F)
    α σ z s M hs hz hc'
  refine ⟨g,hg,pool254 D f g _ hm' ?_,hg'⟩
  intro x
  exact rearrange254 (hq' x)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rearrange254
#print axioms Erdos366.Skeleton.Neutral.uniform254
