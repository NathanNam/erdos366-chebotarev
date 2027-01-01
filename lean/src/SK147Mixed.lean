import SK144Iso
import SK147Grid
import SK147Ground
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

abbrev PairSpace := (first d a).Ω × (spare d a).Ω

variable {W : World Z.series} {u : W.Val (fun _ => PairSpace d a)}

theorem mixedFacts (hu : W.Sees (mixedReading d b t U p v a l Z) u) :
    W.Sees ((base (first d a) b.pr l).read Z) (fun i w => (u i w).1) ∧
    W.Sees ((base (spare d a) b.pr l).read Z) (fun i w => (u i w).2) ∧
    ∀ (α : Fin a.A) (z : Fin (batch G)) (j : TestIndex d),
      W.HasTapMod (.full a.out) (a.floor α + localDepth d b t U p v j) 0
        (fun i w => signal (first d a) α z (localBasis d b p v j) (u i w).1 +
          signal (spare d a) α z (localBasis d b p v j) (u i w).2) := by
  unfold mixedReading at hu
  have hs := (World.sees_comap (.of_forall fun _ => (iso_env d a).local)).mp hu
  have hm := hs.2
  rw [mixedTest,WindowPrice.Test.read_add,World.sees_sup,splitBase,
    WindowPrice.Test.read_add,World.sees_sup,WindowPrice.Test.read_pull,
    WindowPrice.Test.read_pull] at hm
  have hx := ((World.sees_comap (.of_forall fun _ => takeFirst_local d a)).mp hm.1.1).2
  have hz := ((World.sees_comap (.of_forall fun _ => takeSpare_local d a)).mp hm.1.2).2
  refine ⟨?_,?_,?_⟩
  · simpa only [iso_first] using hx
  · exact hz
  intro α z j
  have hr := ((seesExtension Z _ _ _).mp hm.2).2 α z j
  apply hr.congr
  refine .of_forall fun i => funext fun w => ?_
  exact (mixed_signal_add d a (localBasis d b p v) α z j (iso d a (u i w))).trans
    (by rw [iso_first,iso_spare])

theorem spareBase : reservePresent d b t U p v a l Z := by
  refine Read.le_iff.mpr fun W u hu => ?_
  exact (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
    ⟨hu.assigns,(mixedFacts d b t U p v a l Z hu).2.1⟩

/-- One spare reading suffices for the entire changed test. -/
theorem firstFromRows : recoverFirst d b t U p v a l Z := by
  let M := localBasis d b p v
  let h := localDepth d b t U p v
  refine ⟨(extension (spare d a) M h).read Z,Read.le_iff.mpr fun W u hu => ?_⟩
  obtain ⟨hy,hd⟩ := World.sees_sup.mp hu
  have hx := mixedFacts d b t U p v a l Z hy
  have hz := ((seesExtension Z (spare d a) M h).mp
    ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hd).2).2
  refine (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hy.assigns,?_⟩
  rw [changed,WindowPrice.Test.read_add,World.sees_sup,seesExtension]
  refine ⟨hx.1,hx.1.assigns,?_⟩
  intro α z j
  refine ((hx.2.2 α z j).sub (hz α z j)).congr (.of_forall fun i => funext fun w => ?_)
  exact add_sub_cancel_right _ _

end
end Erdos366.Skeleton.Neutral
