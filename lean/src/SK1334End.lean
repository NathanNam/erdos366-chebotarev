import SK1333End
import SK1190End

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


open Finset WindowPrice Profile Sensor ScaledModel ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1800000
set_option maxRecDepth 67000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {n : ℕ} {A : Fin n → Test1162 K} {a : ℝ}
    (pp : ∀ i, Page1181 (A i) a) (S c : ℝ)
    {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {y : ∀ j, T j → sample1254 pp}
    (he : (sheets1254 pp L (shifts1256 A a S c)).Ext Γ y)

omit [∀ j, Finite (T j)] [∀ j, Nonempty (T j)] in
theorem physical1334 (y : ∀ j, T j → sample1254 pp) (j : L.ι) :
    let sheets := sheets1254 pp L (shifts1256 A a S c)
    ((sheets.shift (fun _ => up c)).b j).comap (y j) = pageBody1190 a pp S L y j := by
  intro sheets
  change ((sheets.b j).shift (up c)).comap (y j) = _
  simp only [sheets,sheets1254,pageBody1190,Body.sum_shift,Body.comap_sum,
    Body.comap_shift,Body.comap_comap,Body.shift_shift]
  refine sum_congr rfl fun i _ => ?_
  rw [← up_add,shifts1256,show a - (c + ((A i).level:ℝ)*S) + c = a - ((A i).level:ℝ)*S by ring,
    up_sub]
  rfl

include he in
theorem extension1334 (hp : ∀ i, starts1190 (A i) a (pp i))
    (hΔ : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u)
      (Γ.shift (fun _ => up c)) Δ) :
    extends1162 L S Δ A (fun j x i => (pp i).pr (y j x i)) := by
  apply extends1190 a pp S L Δ y hp
  have h := he.shift (fun _ => up c)
  filter_upwards [hΔ,L.eventually_iff.mp h.more,L.eventually_iff.mp h.local'] with m hm hm' hl
  filter_upwards [hm',hl] with j hj hk
  obtain ⟨b,hb⟩ := hj
  rw [← (hm j).1,← (hm j).2,hb,physical1334 L pp S c y]
  exact ⟨hk,b,rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physical1334
#print axioms Erdos366.Skeleton.Neutral.extension1334
