import SK463End
import SK400End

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


open Erdos366.Prices.Cut Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] (P : WindowPrice.Mux K A J (Fin 2) N)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {ι : K →+* F} (S : Gauss.System ι)
set_option maxHeartbeats 12000000
set_option maxRecDepth 17000

theorem obtain467 (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ, 0 ≤ η →
    ∀ (n B : ℕ) (φ : K →+* ℂ) (W : Frame442 F N) (x₀ : P.Assign b),
    let U := noise298 P b
    let Y := P.rig ι 1 H true b
    let L := packet444 P b (mirror446 ι φ) W
    let D := recode290 Y.trial (route290 P b)
    let z := S.arena.x (grid418 P κ M C R T H b α η)
    let f := ev331 U S.arena.emb z
    let y := fun i x => f (output417 P b Y n L i x)
    ∃ Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → aux342 P b F,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      witness463 P b ι W H φ n B x₀ Q ∧
      (⟨D.gears.idx,D.gears.lay,original300 D U Q S.arena.emb z⟩ :
        Fam S.cold.lab.K (P.Assign b)) ∈
        (∑ i : Fin 2, (Leg.power S.cold.lab (y i)).atSite (Y.trial.site i)).lower := by
  filter_upwards [cold400 P S κ M C R T] with H hH
  intro b hb α η hη n B φ W x₀ U Y L D z f y
  obtain ⟨d,_,hd⟩ := fixed444 P W
  have hs := shared444 P b (mirror446 ι φ) W x₀
  obtain ⟨Q,h₀,hq,hc⟩ := hH b hb α η hη Y (Y.trial.site (0 : Fin 2)) (fun _ => rfl) n B L x₀
    (fun x => old417 P b d (L x) (hd _ _ x)) (fun x => (hs x).1)
    (fun x => (hs x).2.1) (fun x => (hs x).2.2.1) (fun x => (hs x).2.2.2.1)
    (fun x => (hs x).2.2.2.2)
  exact ⟨Q,h₀,hq ℂ,hc⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.obtain467
