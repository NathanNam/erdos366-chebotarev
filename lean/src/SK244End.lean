import SK244Capped
import SK244Pair
import SK244Shift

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


open Finset
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
open PowerPrice
attribute [local instance] Cone.costs
variable {X J D : Type} {A : Env X}
  (R : WindowPrice.Mux E A J D 1) (b : ℝ) (u v : D)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
local notation "ν₀" => Var (R.Assign b) R.Term
set_option maxHeartbeats 10000000

/-- Compare a one-page conjugate pair directly with the actual
currentCharge. All assignments and batch coordinates are pooled.
This controls the quadratic and logarithmic expression only. -/
theorem sensorPair244 [Fintype (ν₀ → Bool)]
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n)
    (hd : u ≠ v) (hi : (R.win u).d = 1) (hj : (R.win v).d = 1)
    (hpi : Fintype.card (R.Piece u) = 1) (hpj : Fintype.card (R.Piece v) = 1)
    (hp : R.page u 0 = R.page v 0) (value : X → E)
    (h₁ : ∀ s, ((R.win u).x s : E) = z.2.1 (value s))
    (h₂ : ∀ s, ((R.win v).x s : E) = w.2.1 (value s))
    (input : Fin (batch G) → (p.pkt a (.inl (.inl i))).Ω → R.Assign b)
    (hr : ∀ k r, value ((input k r).1 (R.page u 0)) = sample244 d p a i l k r)
    (τ : (E →+* ℂ) → (AlgebraicClosure E →+* ℂ)) (he : ∀ φ s, τ φ (ι₀ s) = φ s)
    (U : (E →+* ℂ) → R.Term u → ℂ) (V : (E →+* ℂ) → R.Term v → ℂ) :
    let y := Real.sqrt (1+(rmsCap d p a i l)^2)
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let D₀ := H*W/((H+m)*(H+n))
    let c := fun φ => ((y:ℂ)*U φ (0,none))*((y:ℂ)*V φ (0,none))/(W:ℂ)
    let I := fun k : R.Term u => (Sum.inl ⟨u,k⟩ : ν₀)
    let J := fun k : R.Term v => (Sum.inl ⟨v,k⟩ : ν₀)
    let f := fun φ k r =>
      (𝔼 e : ν₀ → Bool, signedQ241 I J (0,none) (0,none)
        (wire244 R (τ φ) b u (U φ) (input k r)) (wire244 R (τ φ) b v (V φ) (input k r)) (c φ) e)/2 -
      (h+m+n)/2 - (m * Real.log A + n * Real.log B + h * Real.log D₀)/2
    (∀ φ k, ‖U φ (0,k)‖^2 = m*A/y^2) → (∀ φ k, ‖V φ (0,k)‖^2 = n*B/y^2) →
    (∀ φ k, ‖U φ (1,some k)‖^2 = q*D₀) → (∀ φ k, ‖V φ (1,some k)‖^2 = t*D₀) →
    (p.tag l).mass * batch G *
      ((rawOne (q,q+m)+rawOne (t,t+n))/2 + (m+n)*Real.log y +
        (𝔼 φ, 𝔼 k, 𝔼 r, f φ k r)) < currentCharge d p a i l := by
  intro y h H W A B D₀ c I J f hU hV hU' hV'
  refine capped244 d p a i l z w hu hne hφ hz hw hm hn f ?_
  intro φ k r
  have hs : ∀ s, τ φ (ι₀ ((R.win v).x s : E)) =
      star (τ φ (ι₀ ((R.win u).x s : E))) := by
    intro s
    have hv : w.2.1 = partner φ z.2.1 := by rw [hφ φ,partner_involutive]
    rw [h₁,h₂,he,he,hv,partner_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  have hq' := (matched244 R (τ φ) b u v (U φ) (V φ) (input k r)
    hd hi hj hpi hpj hp hs hq ht hm hn (floor244 d p a i l)
    (hU φ) (hV φ) (hU' φ) (hV' φ)).2
  rw [h₁,he,hr] at hq'
  unfold f
  rw [sub_add_eq_add_sub]
  exact hq'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensorPair244
