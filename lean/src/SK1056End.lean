import SK1055End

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


open Real Finset Sensor Profile Erdos366.Chain
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

open Matrix MvPolynomial Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}
    {ps : Program I D K}

variable [IsAlgClosed F]

def weight1056 (w : Fin (bs.length+1) → D → ℝ) (u : ℝ) (j : Z.I) : Option I → ℝ
  | none => -(u / Z.b j)
  | some i => labeled1052 hb w i / Z.b j

def data1056 (w : Fin (bs.length+1) → D → ℝ) (u : ℝ) (j : Z.I) :=
  S.arena.x (weight1056 hb Z w u j)

theorem supply1056 (u : ℝ) {G : ℝ} (hg : 2*(max 0 u+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    (hp : Prepared ρ T φ a bs ps) :
    let L := Z.coldLab p
    let z := fun j => data1056 hb Z w u j ∘ some
    let t := fun j => data1056 hb Z w u j none
    (∀ k i, ∀ᶠ j in L.u, ∀ s,
      (L.lab j).av (feeds1053 f₀ (z j) (t j) (length1054 hp) k i s) ≤ exp (-(G/2/L.b j))) ∧
    (∀ k, ∀ᶠ j in L.u, ∀ i r,
      (L.lab j).av (mix1053 f₀ (z j) (t j) (length1054 hp) k i r) ≤
        exp (-(safe936 (w k.succ) (max 0 u+1) i r/L.b j))) ∧
    (∀ i, ∀ᶠ j in L.u, (L.lab j).av (z j (e i)) = exp (-(w 0 i /L.b j))) := by
  intro L z t
  have H := cold1055 hb Z p (ν:=fun _ => Option I) (fun _ => id) (weight1056 hb Z w u)
    u hg l w hl hw ho hp (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨fun k i => H.mono fun _ hh => (hh.2 k).2 i,
    fun k => H.mono fun _ hh => (hh.2 k).1, fun i => H.mono fun _ hh => hh.1 i⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight1056
#print axioms Erdos366.Skeleton.Neutral.data1056
#print axioms Erdos366.Skeleton.Neutral.supply1056
