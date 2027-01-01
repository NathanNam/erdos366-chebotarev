import SK284On
import SK284Off
import SK284Switch
import SK284Partner
import SK282Scale
import SK282Actual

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


open PowerPrice Finset Erdos366.Prices.Cut
open scoped BigOperators
section Switching
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)


variable (pairedAt : (K →+* ℂ) → Prop)

def offset284 (α q t m n y : ℝ) (φ : K →+* ℂ) : ∀ i, P.Term i → ℝ :=
  if pairedAt φ then offset280 P α q t m n y else shift280 P α (m/y^2) (n/y^2) q t

def bound284 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) : ℝ :=
  if pairedAt φ then bound280 P q t m n y D φ else offBound284 P q t m n y D φ

def budget284 (T α κ q t m n y : ℝ) (D : ℕ) : ℝ :=
  let R := P.rig ι₀ 1 T true D
  𝔼 φ : K →+* ℂ, (κ / D * bound284 P pairedAt q t m n y D φ +
    (R.cold U₀ (wt (numerator280 P T κ (offset284 P pairedAt α q t m n y φ)) D)
      - R.cold U₀ (wt (P.score 1 T 0 0) D)))

/-- One batch. A pair is coupled exactly at the chosen infinite places.
Conjugacy is required only there. -/
theorem varying284 (α κ : ℝ)
    (hinv : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → pairedAt τ = pairedAt σ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ φ : K →+* ℂ, pairedAt φ → ∀ (k : I) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε → ∀ D : ℕ, 0 < D →
      deformation210 P d T D α ε κ (budget284 P d pairedAt T α κ q t m n y D) := by
  obtain ⟨p,_,hev⟩ := majorOn284 P α hi hj hpi hpj hp hq ht hm hn hy
  obtain ⟨M,hM⟩ := hev.exists
  refine switch284 P d α κ M (offset284 P pairedAt α q t m n y)
    (fun φ _ => if pairedAt φ then p else 0) (bound284 P pairedAt q t m n y) ?_ ?_ ?_
  · intro τ σ h
    simp only [offset284,hinv τ σ h]
  · intro D τ σ h
    simp only [bound284,hinv τ σ h,invariant280 P q t m n y D τ σ h,
      offInvariant284 P q t m n y D τ σ h]
  · intro T D hD r F hF alg R he σ z
    by_cases h : pairedAt (σ.comp (algebraMap K F))
    · simp only [offset284,bound284,ite_eq_left h]
      exact hM T D hD F R he σ z (hc _ h)
    · simp only [offset284,bound284,ite_eq_right h,Rat.cast_zero]
      exact majorOff284 P α M hi hj hpi hpj hp hq ht hm hn hy T D hD F R he σ z

end Switching
section Actual
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
variable (D : PairData181)

/-- Actual labels determine the branch separately at each embedding.
This assertion does not assume a globally paired second label. -/
theorem actual284 (α : ℝ) (z w : L × Gal(E/ℚ) × Band)
    (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω)
    (top : Fin 2 × Fin (batch G) → ℝ)
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    let R := solo282 d p a i l z w tap top
    ∀ᶠ T : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε → ∀ r : ℕ, 0 < r →
      deformation210 R D T r α ε p.κ₀
        (budget284 R D (fun φ => z.2.1 = partner φ w.2.1) T α p.κ₀ q t m n y r) := by
  intro R
  refine varying284 R D (fun φ => z.2.1 = partner φ w.2.1) α p.κ₀
    (labels284 z.2.1 w.2.1) (fun _ => rfl) (fun _ => rfl)
    (fun k => full282 R (0,k) rfl) (fun k => full282 R (1,k) rfl)
    (fun _ => rfl) ?_ hq ht hm hn hy
  intro φ h k r
  have hw : w.2.1 = partner φ z.2.1 := by rw [h,partner_involutive]
  dsimp only [R]
  rw [second282,first282,hw,partner_spec,ComplexEmbedding.conjugate_coe_eq]
  rfl
end Actual

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offset284
#print axioms Erdos366.Skeleton.Neutral.bound284
#print axioms Erdos366.Skeleton.Neutral.budget284
#print axioms Erdos366.Skeleton.Neutral.varying284
#print axioms Erdos366.Skeleton.Neutral.actual284
