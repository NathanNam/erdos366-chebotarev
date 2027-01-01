import SK1058End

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


open Matrix Real Finset Sensor Profile ScaledModel Erdos366.Chain
variable {K D R I : Type} [Field K] [NumberField K] {v : FinPlace K}
    [Fintype D] [DecidableEq D] [CommRing R]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} {N : ℕ} {ps : Program I D R}
    (f : R →+* L.B) (z : L.I → I → L.B) (t : L.I → L.B)
    (hl : ps.length = N)
    {G : Type} [Field G] [CharZero G] [IsAlgClosed G]
    (P : Finset Nat.Primes) (σ : G →+* L.B) {V : Type}
    (proj : ∀ j, X j → V) (g : Fin N → D → V → G) (τ : G →+* G)
set_option maxHeartbeats 1350000
set_option maxRecDepth 44000
local notation "U" => Fin (N+1) × D

def target1059 : D ⊕ D → D := Sum.elim id id
def action1059 (τ : G →+* G) : D ⊕ D → G →+* G :=
  Sum.elim (fun _ => RingHom.id G) (fun _ => τ)
def invert1059 : D ⊕ D → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem actual1059 :
    let f₀ := fun k i => signal1017 P σ proj U (g k i)
    let n₀ := fun k i => letter998 (X:=X) P G σ U (k,i) false
    let y₀ := fun (k : Fin N) (s : D ⊕ D) =>
      component1018 P σ proj (k.castSucc,target1059 s)
        (g k (target1059 s)) (action1059 τ s) (invert1059 s)
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc)
      (fun i s m => feeds1053 f (z m) (t m) hl k i s) (fun _ => y₀ k)
    let a := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id G) false
    let d := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) τ true
    raw983 x₀ (n₀ (Fin.last N)) (fun k m => mix1053 f (z m) (t m) hl k) 0 =
      result1058 (ps:=ps) f z t a d (n₀ (Fin.last N)) := by
  intro f₀ n₀ y₀ x₀ a d
  have hx : x₀ = route1058 f z t hl a d := by
    funext k i j u
    unfold x₀ rawInput984 route1058
    apply congrArg (fun w => a k i j u + w)
    apply Finset.sum_congr rfl
    intro s _
    cases s <;> rfl
  rw [hx]
  exact output1058 f z t hl a d _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.target1059
#print axioms Erdos366.Skeleton.Neutral.action1059
#print axioms Erdos366.Skeleton.Neutral.invert1059
#print axioms Erdos366.Skeleton.Neutral.actual1059
