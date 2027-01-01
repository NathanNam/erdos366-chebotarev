import SK297Shield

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


open Gauss OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000


def noise298 (b : ℝ) : Finset ν[b] :=
  Finset.univ.image (fun p : P.Noise => .inl ⟨p.1,p.2.1,some p.2.2⟩)

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] in
theorem quiet298 (T b α ε : ℝ) (v : ν[b]) (hv : v ∈ noise298 P b) :
    modeW291 P b true (sensorW210 P T b α ε) v = 0 := by
  obtain ⟨⟨s,j,l⟩,_,rfl⟩ := Finset.mem_image.mp hv
  exact quiet290 P b T α ε s j l

theorem first298 (T b : ℝ) (s : D) (x : P.Assign b) :
    (modeY291 P b true (P.rig ι₀ 1 T true b).trial).coeff s
      (⟨0,Nat.card_pos⟩ : Fin (Nat.card (P.Assign b))) x = 1 := by
  change bind290 (route290 P b) ((P.rig ι₀ 1 T true b).trial.coeff s ⟨0,Nat.card_pos⟩ x) = 1
  simp [Rig.trial,PowerPrice.mark]

def trial298 (T b : ℝ) (m : Option ℕ) : Trial E₀ ν[b] (P.Assign b) :=
  match m with
  | none => modeY291 P b false (P.rig ι₀ 1 T true b).trial
  | some n => if n = 0 then modeY291 P b true (P.rig ι₀ 1 T true b).trial
    else shield297 (modeY291 P b true (P.rig ι₀ 1 T true b).trial)
      (fun _ => (⟨0,Nat.card_pos⟩ : Fin (Nat.card (P.Assign b)))) (first298 P T b)
      (noise298 P b) n

theorem compare298 (T b α ε : ℝ) (m : Option ℕ)
    {F : Type} [Field F] {a : Arena E₀ F} {p : PriceAt F} (hp : Good a p) :
    (trial298 P T b m).price a p (modeW291 P b m.isSome (sensorW210 P T b α ε)) =
      (P.rig ι₀ 1 T true b).trial.price a p (sensorW210 P T b α ε) := by
  cases m with
  | none => rfl
  | some n =>
    have he := equal290 P b (P.rig ι₀ 1 T true b).trial hp (sensorW210 P T b α ε)
    rw [trial298]
    split
    · exact he
    exact (same297 _ _ (first298 P T b) _ n _ (quiet298 P T b α ε) hp.generic).trans he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise298
#print axioms Erdos366.Skeleton.Neutral.quiet298
#print axioms Erdos366.Skeleton.Neutral.first298
#print axioms Erdos366.Skeleton.Neutral.trial298
#print axioms Erdos366.Skeleton.Neutral.compare298
