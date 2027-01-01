import SK1204End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)

def mix1205 (k : M.ι) (y : space1203 (p:=p) P₀ M k) :=
  ∑ j : ↥p, u k * val1163 P₀ M ι₀ k (y j)

variable {W : World M.series} (z : W.Val (space1203 (p:=p) P₀ M))

def part1205 (j : ↥p) : W.Val M.R := fun k w => u k * val1163 P₀ M ι₀ k (z k w j)

theorem sum1205 : (fun k w => mix1205 P₀ M ι₀ u k (z k w)) =
    ∑ j : ↥p, part1205 P₀ M ι₀ u (W:=W) z j := by
  funext k w
  simp [mix1205,part1205]

theorem away1205 (hz : W.Sees (seeds1203 P₀ M a) z)
    (i j : ↥p) (hne : j ≠ i) (f : ℝ → ℝ) :
    W.Has (M.view (focus1204 hp i) .id 0 f) (part1205 P₀ M ι₀ u (W:=W) z j) := by
  have hh := hp.apart i.property j.property (fun h => hne (Subtype.ext h.symm))
  refine has_auto_apart ?_ ?_ (hp.le j.property) hh
  · exact ((assigns_pi.mp hz.assigns j).typed (typed1163 j.val P₀ M ι₀)).map
      (fun k w => u k * w)
  rw [up_zero]
  exact hz.assigns.zero.map (fun k y => u k * val1163 P₀ M ι₀ k (y j))

theorem quiet1205 (ht : t.Valid) (ha : ∀ j, 0 ≤ a j) (hu : M.Val u d)
    (hz : W.Sees (seeds1203 P₀ M a) z) (i : ↥p) :
    W.Has (M.view (focus1204 hp i) .id 0 (crop1204 t.cap (a i) d))
      (fun k w => mix1205 P₀ M ι₀ u k (z k w)) := by
  rw [sum1205 P₀ M ι₀ u (W:=W) z]
  refine has_sum fun j _ => ?_
  by_cases he : j = i
  · subst j
    have hx := sees_bot.mp ((sees_raise (ha i)).mp (sees_pi.mp hz i))
    have hk := hx.zero.map (val1163 P₀ M ι₀)
    rw [shift_at,sub_neg_eq_add,zero_add] at hk
    have hy := (assigns_pi.mp hz.assigns i).typed (typed1163 i.val P₀ M ι₀)
    exact has_mul_auto (radial1204 ht.radial_cap (ha i) hu.nonneg)
      (ha i) hu (hy.mono (hp.le i.property)) hk
        (fun _ _ => listen_eq_zero.mpr (min_le_right ..))
  exact away1205 P₀ M ι₀ a hp u z hz i j he _

include hp in
theorem recover1205 (ht : t.Valid) (ha : ∀ j, 0 ≤ a j) (hu : M.Val u d)
    (hz : W.Sees (seeds1203 P₀ M a) z)
    (hm : W.Has (M.win I .id 0 t.cap) (fun k w => mix1205 P₀ M ι₀ u k (z k w))) :
    W.Sees (ears1203 P₀ M ι₀ a d t) z := by
  rw [sum1205 P₀ M ι₀ u (W:=W) z] at hm
  refine sees_pi.mpr fun i => ?_
  have hx := sees_bot.mp ((sees_raise (ha i)).mp (sees_pi.mp hz i))
  have hk := hx.zero.map (val1163 P₀ M ι₀)
  rw [shift_at,sub_neg_eq_add,zero_add] at hk
  have hy := (assigns_pi.mp hz.assigns i).typed (typed1163 i.val P₀ M ι₀)
  have hq := WindowPrice.Mux.Schedule.Run.has_of_sum i
    (hm.mono (M.view_le_win (c:=focus1204 hp i) ht.radial_cap))
    (fun j hne => away1205 P₀ M ι₀ a hp u z hz i j hne _)
  have hr := (has_piece_iff (c:=focus1204 hp i) (hy.map (fun k x => u k * x))).mp hq
  rw [sees_raise (ha i),sees_read (typed1163 i.val P₀ M ι₀)]
  exact ⟨hx,(pull1163 i.val M ht.radial_cap (ha i) hu hy hk).mp hr⟩

include hp in
theorem typed1205 :
    ∀ᶠ k in M.U, (env1203 (p:=p) P₀ M k).Typed I (mix1205 P₀ M ι₀ u k) := by
  refine .of_forall fun k y y' h => ?_
  refine sum_congr rfl fun j _ => congrArg (u k * ·) ?_
  have ht : (atom1163 j.val P₀ M k).Typed j.val (val1163 P₀ M ι₀ k) := Env.typed_atom
  exact (ht.mono (hp.le j.property)) (h j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mix1205
#print axioms Erdos366.Skeleton.Neutral.part1205
#print axioms Erdos366.Skeleton.Neutral.sum1205
#print axioms Erdos366.Skeleton.Neutral.away1205
#print axioms Erdos366.Skeleton.Neutral.quiet1205
#print axioms Erdos366.Skeleton.Neutral.recover1205
#print axioms Erdos366.Skeleton.Neutral.typed1205
