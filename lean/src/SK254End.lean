import SK254Arch
import SK250Field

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

/-- A common finite sensor field and, at every infinite place, an actual
twist, radius, and shift meeting the specialization and torus clauses.
The cutoff for M can be prescribed in advance. -/
theorem simultaneous254 (T : ℝ) {r : ℝ} (hr : 0 < r) [Fintype (P.Assign r)]
    [Fintype (ν[r] → Bool)] (D : ℕ) (hD : 0 < D) (α m₀ : ℝ)
    (hi : (P.win 0).d = 1) (hj : (P.win 1).d = 1)
    (hpi : Fintype.card (P.Piece 0) = 1) (hpj : Fintype.card (P.Piece 1) = 1)
    (hp : P.page 0 0 = P.page 1 0)
    (hc : ∀ (φ : K →+* ℂ) z, φ ((P.win 1).x z : K) = star (φ ((P.win 0).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let d := H*W/((H+m)*(H+n))
    let a := fun (φ : K →+* ℂ) (x : P.Assign r) => φ ((P.win 0).x (x.1 (P.page 0 0)) : K)
    let f := fun φ x => (m+n)/2 * Real.log (1+jointConstant/y) +
      (m+n)/2 * ((‖a φ x‖^2+1)/y^2 - 1) +
      (h+m+n)/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
      (m * Real.log A + n * Real.log B + h * Real.log d)/2
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
    ∃ (R : Rig F (P.Assign r) P.Term),
      (∀ i k x, F.val.toRingHom (R.coeff i k x) = (P.rig ι₀ 1 T true r).coeff i k x) ∧
      extend197 F.val.toRingHom R.trial = (P.rig ι₀ 1 T true r).trial ∧
    ∃ (p : InfinitePlace F → ℚ) (M : InfinitePlace F → ℝ)
        (s : InfinitePlace F → ν[r] → ℝ),
      (∀ v, 0 < p v ∧ m₀ ≤ M v ∧ ∀ i k, s v (.inr (i,k)) = 0) ∧
      (∀ v x, Erdos366.Prices.Cut.atOne
        (wire250 R D (pairPoly252 (0,none) (0,none) (p v:F)) x) = R.trial.gears.coeff x) ∧
      ∀ (v : InfinitePlace F) (z : Option ν[r] → ℂ),
        (∀ o, ‖z o‖ = Real.exp (o.elim (-M v) (fun l => s v l - r*sensorF210 P r α l))) →
        ∃ g : (ν[r] → Bool) → P.Assign r → ℝ, (∀ e x, 0 ≤ g e x + 0) ∧
          (𝔼 e, 𝔼 x, g e x) ≤ limit254 D (f (v.embedding.comp (algebraMap K F))) ∧
          ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom v.embedding (twist252 v.embedding z e)
            (wire250 R D (pairPoly252 (0,none) (0,none) (p v:F)) x k)‖^2) ≤ Real.exp (2*g e x) := by
  intro h H W A B d a f
  obtain ⟨F,hF,_,R,he,ht',hone⟩ := field250 P T r ∅
  let : FiniteDimensional K F := hF
  have hu := arch254 P hr F R he D hD α hi hj hpi hpj hp hc hq ht hm hn hy
  have places := fun v : InfinitePlace F => hu v.embedding
  choose p hpos hev using places
  have usable := fun v => ((eventually_ge_atTop m₀).and (hev v)).exists
  choose M hM hs using usable
  choose s hzero htor using hs
  exact ⟨F,hF,R,he,ht',p,M,s,fun v => ⟨hpos v,hM v,hzero v⟩,fun _ => hone D _,htor⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simultaneous254
