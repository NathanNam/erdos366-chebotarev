import SK154SupportBase
import SK154SupportDet

/-! A finite set for each individual padded stage. It may depend on all
the scales through the determinant. No uniform set over stages is used. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

theorem stage_support (d : Presentation x y P S L n) (b : Stage d)
    (hD : d.Regular) (hw : Wdata x y b.family) (hy : d.ExactFamily b.Y b.family)
    (hp : padded d b) (hxy : Nonrational x y) (he : Even n) :
    ∃ pr : Finset Nat.Primes, support d {b with pr := pr} := by
  have hs := Filter.eventually_all.mpr (fun j : S => stage_contact (d.scalarStep j))
  have hc := Filter.eventually_all.mpr (fun i : P => stage_contact (d.step i))
  have hl := Filter.eventually_all.mpr (fun i : P =>
    Filter.eventually_all.mpr (fun l : L => stage_contact (d.leafStep i l)))
  have hd := Filter.eventually_all.mpr (fun g : Gal(E/ℚ) =>
    Filter.eventually_all.mpr (fun m : Fin d.mesh.N =>
      stage_eventually_unit (stage_det_ne d b hp g (d.mesh.z m.val))))
  have fin := eventually_cofinite.mp
    ((stage_jet d b hw hy hxy he).and (hs.and (hc.and (hl.and hd))))
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨insert two fin.toFinset, ⟨two, mem_insert_self _ _⟩, ?_⟩
  intro p h v
  have hg : p ∉ fin.toFinset := fun h' => h (mem_insert_of_mem h')
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hg
  obtain ⟨hj,hsc,hc',hl',hd'⟩ := hg
  refine ⟨(hj v).1,(hj v).2,fun j => hsc j v,
    fun i => ⟨hc' i.val v,fun l => hl' i.val l v⟩,?_⟩
  intro g m u hu
  exact (stage_det_on_cell d b hD g m u ⟨hu.1.le,hu.2⟩ p v).trans (hd' g m v)

end
end Erdos366.Skeleton.Neutral
