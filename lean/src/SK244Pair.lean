import SK244Local
import SK244One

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
open scoped BigOperators
attribute [local instance] Cone.costs

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
  (P : WindowPrice.Mux K A J D 1) (τ : AlgebraicClosure K →+* ℂ)
  (b : ℝ) (i j : D) (U : P.Term i → ℂ) (V : P.Term j → ℂ) (x : P.Assign b)

local notation "ι₀" => algebraMap K (AlgebraicClosure K)
local notation "ν₀" => Var (P.Assign b) P.Term

/-- A single live page, using every term of both sensors including
the terminal coordinates. The phase of the coupling comes from the
actual two active coordinates. -/
theorem matched244 [Fintype (ν₀ → Bool)] (hne : i ≠ j)
    (hi : (P.win i).d = 1) (hj : (P.win j).d = 1)
    (hpi : Fintype.card (P.Piece i) = 1) (hpj : Fintype.card (P.Piece j) = 1)
    (hp : P.page i 0 = P.page j 0)
    (hc : ∀ z, τ (ι₀ ((P.win j).x z : K)) = star (τ (ι₀ ((P.win i).x z : K))))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    let c := ((y:ℂ)*U (0,none))*((y:ℂ)*V (0,none))/(R:ℂ)
    let a := τ (ι₀ ((P.win i).x (x.1 (P.page i 0)) : K))
    let u := fun k : P.Term i => (Sum.inl ⟨i,k⟩ : ν₀)
    let v := fun k : P.Term j => (Sum.inl ⟨j,k⟩ : ν₀)
    (∀ k, ‖U (0,k)‖^2 = m*A/y^2) → (∀ k, ‖V (0,k)‖^2 = n*B/y^2) →
    (∀ k, ‖U (1,some k)‖^2 = q*d) → (∀ k, ‖V (1,some k)‖^2 = t*d) →
    ‖c‖ < 1 ∧
    (𝔼 r : ν₀ → Bool, signedQ241 u v (0,none) (0,none)
        (wire244 P τ b i U x) (wire244 P τ b j V x) c r)/2 -
      (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
      (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
        (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) := by
  intro h H R A B d c a u v hU hV hU' hV'
  have hu : Function.Injective u := by intro k l he; simpa [u] using he
  have hv : Function.Injective v := by intro k l he; simpa [v] using he
  have hd : ∀ k l, u k ≠ v l := fun k l e => hne (congrArg Sigma.fst (Sum.inl.inj e))
  have hy' := zero_lt_one.trans_le hy
  have hne' := Complex.ofReal_ne_zero.mpr hy'.ne'
  have h₁ : wire244 P τ b i U x (0,none) = (y:ℂ)*U (0,none)*a/y := by
    rw [signal244]
    unfold a
    field_simp
  have h₂ : wire244 P τ b j V x (0,none) = (y:ℂ)*V (0,none)*star a/y := by
    rw [signal244,← hp,hc]
    unfold a
    field_simp
  apply local244 u v hu hv hd _ _ (0,none) (0,none) a _ _ hq ht hm hn hy h₁ h₂
  · rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy',hU]
    exact mul_div_cancel₀ _ (pow_pos hy' 2).ne'
  · rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy',hV]
    exact mul_div_cancel₀ _ (pow_pos hy' 2).ne'
  rw [diagonal244 P τ b i U x hi hpi (hU none) (fun k => hU (some k)) hU',
    diagonal244 P τ b j V x hj hpj (hV none) (fun k => hV (some k)) hV',← hp,hc,norm_star]
  change m*A/y^2*(‖a‖^2+1) + q*d + (n*B/y^2*(‖a‖^2+1) + t*d) ≤
    (m*A+n*B)*((‖a‖^2+1)/y^2) + (q+t)*d
  exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matched244
