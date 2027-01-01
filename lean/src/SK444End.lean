import SK442End
import SK443End
import SK440End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (a : K →+* F)
local notation "U₀" => noise298 P b
local notation "U₁" => unitSet302 U₀
local notation "V₀" => aux342 P b F
local notation "Q₀" => MvPolynomial (↥U₁ ⊕ ↥U₁) F
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000

variable (W : Frame442 F N)

def packet444 (x : P.Assign b) : Data382 V₀ N :=
  build442 W P b
    (fun j => MvPolynomial.rename (corner400 U₀) (dual443 P b a 1 j (slot430 P b 1 j x)))
    (fun j => MvPolynomial.rename (corner400 U₀) (dual443 P b a 0 j (slot430 P b 0 j x)))

theorem shared444 (x : P.Assign b) : shared431 P b (packet444 P b a W) x :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem local444 : local431 P b (packet444 P b a W) := by
  constructor
  · intro j x y h
    simp only [packet444,build442,h]
  · intro j x y h
    simp only [packet444,build442,h]

theorem fixed444 [Algebra.IsAlgebraic ℚ F] :
    ∃ d : F, d ≠ 0 ∧ ∀ b : ℝ, ∀ a : K →+* F, ∀ x : P.Assign b,
      fixed417 P b d (packet444 P b a W x) := by
  obtain ⟨d,hd,h⟩ := frame442 W P
  exact ⟨d,hd,fun b a x => h b
    (fun j => dual443 P b a 1 j (slot430 P b 1 j x))
    (fun j => dual443 P b a 0 j (slot430 P b 0 j x))
    (fun j => integral443 P b a 1 j _) (fun j => integral443 P b a 0 j _)⟩
open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable [NumberField K] [Fintype X] [Nonempty X] [Fintype J]
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v
local notation "β₀" => beta433 κ C R T

variable [Algebra.IsAlgebraic ℚ F]


include v in
theorem actual444 (hS : S.Valid) [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner431 i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner431 i) + 1)
    (hd : ∀ i, (P.win i).d = 1)
    (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (n : ℕ → ℕ) (e : ℕ → K →+* F) (G : Frame442 F N),
    let V := fun k : ℕ => packet444 P k (e k) G
    let w := fun k : ℕ => grid418 P κ M C R T H k (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : Fin 2 => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (output417 P k (Y k) (n k) (V k)) S.arena (w k) p
    ∀ᶠ j in Z.U, pay (Z.b j) S.cold -
      (Y (Z.b j)).cold S (wt (P.score 1 H 0 0) (Z.b j)) <
      -(κ * ∑ i, charge439 P C R T i) + ε := by
  filter_upwards [gap440 P Z v κ M C R T hS hε hw hs hd hR hT] with H hH
  intro α η n e G V
  obtain ⟨d,_,h⟩ := fixed444 P G
  refine hH α η d n V (.of_forall fun j => ?_)
  exact ⟨h _ _,⟨Classical.ofNonempty, shared444 P _ _ G _⟩,local444 P _ _ G⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packet444
#print axioms Erdos366.Skeleton.Neutral.shared444
#print axioms Erdos366.Skeleton.Neutral.local444
#print axioms Erdos366.Skeleton.Neutral.fixed444
#print axioms Erdos366.Skeleton.Neutral.actual444
