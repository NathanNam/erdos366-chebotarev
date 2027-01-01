import SK986End
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

theorem body987 :
    (noise986 C I Y h).Realizes
      (fun j => ∑ k, Body.tap (C.lab j) (up (h k)) (fun z : U → Y j => z k)) := by
  unfold noise986 Read.pi
  refine Read.realizes_finset_sup
    (b:=fun k j => Body.tap (C.lab j) (up (h k)) (fun z : U → Y j => z k)) fun k _ => ?_
  have hp := (Read.realizes_tap (L:=C) (A:=fun j => Env.atom I (Y j))
    (up (h k)) (fun _ => id)).comap
    (B:=fun j => Env.pi (fun _ : U => Env.atom I (Y j)))
    (f:=fun _ z => z k) (.of_forall fun _ _ _ _ r => r k)
  simp only [Body.comap_tap,Function.id_comp] at hp
  exact hp

variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

theorem product987 {bare : Read C A} {b : ∀ j, Body (C.lab j) (X j)}
    (hb : bare.Realizes b) :
    (bare.prod (noise986 C I Y h)).Realizes
      (fun j => (b j).comap Prod.fst +
        ∑ k, Body.tap (C.lab j) (up (h k)) (fun z : X j × (U → Y j) => z.2 k)) := by
  have hp := (hb.comap (B:=fun j => (A j).prod (Env.pi (fun _ : U => Env.atom I (Y j))))
    (f:=fun _ => Prod.fst) (.of_forall fun _ => Env.local_fst)).sup
      ((body987 C I Y h).comap (f:=fun _ => Prod.snd) (.of_forall fun _ => Env.local_snd))
  simp only [Body.comap_sum,Body.comap_tap,Function.comp_def] at hp
  exact hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.body987
#print axioms Erdos366.Skeleton.Neutral.product987
