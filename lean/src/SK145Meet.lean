import SK145Tuple

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

/-- Positions in the source meet. The data are on the same tuple group
and sector. Realizing these five probes with the required properties
from actual prefixes, jets and taps is an outstanding input. -/
structure Parts where
  pre : Places d a → TupleProbe d p v a Z m
  jets : Places d a → TupleProbe d p v a Z m
  flags : Places d a → TupleProbe d p v a Z m
  extra : Places d a → TupleProbe d p v a Z m
  top : Places d a → TupleProbe d p v a Z m

variable (r : Parts d p v a Z m)

def sharedProbe (j : Places d a) : TupleProbe d p v a Z m :=
  ((r.pre j ⊔ r.jets j) ⊓ (r.pre j ⊔ r.flags j)) ⊓ (r.pre j ⊔ r.extra j)

/-- Only two upper probes are used to obtain supply on the reserve. -/
def twoInputs : Prop :=
  ∀ j : Places d a,
    ((r.pre j ⊔ r.jets j).read (fun _ => xTuple d a m j) : ProductRead d p v a Z) ≤
      mixedReading d b t U p v a l Z ∧
    ((r.pre j ⊔ r.flags j).read (fun _ => sumTuple d a m j) : ProductRead d p v a Z) ≤
      mixedReading d b t U p v a l Z

def reservePresent : Prop :=
  (baseReading d b p v a l Z).right (fun _ => (first d a).env) ≤
    mixedReading d b t U p v a l Z

/-- The other input is confined to the spare environment. -/
def recoverFirst : Prop :=
  ∃ D : SpareRead d p v a Z,
    ((changed d b t U a l p v).read Z).left (fun _ => (spare d a).env) ≤
      mixedReading d b t U p v a l Z ⊔ D.right (fun _ => (first d a).env)

/-- Spectral 13420–13430. Subtraction is in the finite quotient, for
the common probe. No exact recovery of the first tuple is needed. -/
theorem reserveSupplied (h₀ : reservePresent d b t U p v a l Z)
    (h : twoInputs d b t U p v a l Z m r) :
    (withBase d b p v a l Z m (sharedProbe d p v a Z m r)).right
      (fun _ => (first d a).env) ≤ mixedReading d b t U p v a l Z := by
  refine Read.le_iff.mpr fun W u hu => ?_
  have hz := hu.mono h₀
  unfold Read.right at hz ⊢
  rw [World.sees_comap (.of_forall fun _ => Env.local_snd)] at hz ⊢
  refine ⟨hz.1,World.sees_sup.mpr ⟨hz.2,World.sees_finset_sup.mpr ⟨hz.2.assigns,?_⟩⟩⟩
  intro j _
  have hx := (World.sees_read (.of_forall fun _ => xTyped d a m j)).mp (hu.mono (h j).1)
  have hm := (World.sees_read (.of_forall fun _ => sumTyped d a m j)).mp (hu.mono (h j).2)
  let Q := sharedProbe d p v a Z m r j
  have ha : Q ≤ r.pre j ⊔ r.jets j := inf_le_left.trans inf_le_left
  have hb : Q ≤ r.pre j ⊔ r.flags j := inf_le_left.trans inf_le_right
  have hs := (hm.2.mono hb).sub (hx.2.mono ha)
  apply (World.sees_read (.of_forall fun _ => zTyped d a m j)).mpr
  refine ⟨hz.2.assigns,?_⟩
  apply hs.congr
  refine .of_forall fun i => funext fun w => ?_
  exact add_sub_cancel_left (xTuple d a m j (u i w)) (zTuple d a m j (u i w).2)

end
end Erdos366.Skeleton.Neutral
