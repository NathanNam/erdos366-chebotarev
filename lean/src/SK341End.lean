import SK340End
import SK252End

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


open Finset
open scoped BigOperators
local notation "size[" r "]" => 2*((r:ℕ)+1)
variable {α T : Type} {l : Filter α} {n : α → ℕ} {D : α → ℂ}
  {z : α → T} {t : T} {u v : T → ℂ}
  {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])
set_option maxHeartbeats 9000000


open scoped Matrix.Norms.L2Operator

def block341 (D : ℂ) (w : Raw337 ℂ) := swap292 ((1-D)*w.x)

theorem blockNorm341 (D : ℂ) (w : Raw337 ℂ) :
    ‖block341 D w‖ = ‖(1-D)*w.x‖ := by
  rw [block341,swap292,pairNorm241]

include hw in
theorem all341 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0))
    (hu : Tendsto (fun j => u (z j)) l (𝓝 (u t))) (hv : Tendsto (fun j => v (z j)) l (𝓝 (v t)))
    (ds : List (T → Link295)) (hs : ∀ f ∈ ds, linkLimit339 l (fun j => f (z j)) (f t)) :
    ∀ᶠ j in l, ∀ p, ‖block341 (D j) (run337 (m:=m) (n j) (D j) ω
      (tail296 (u (z j)) (v (z j))) (ds.map (fun f => f (z j))) p)‖ < 1 := by
  have hh : ∀ᶠ j in l, ∀ p : Fin ds.length → Fin size[m],
      ‖block341 (D j) (run337 (m:=m) (n j) (D j) ω (tail296 (u (z j)) (v (z j)))
        (ds.map (fun f => f (z j))) (fun i => p (Fin.cast (List.length_map ..) i)))‖ < 1 := by
    apply eventually_all.mpr
    intro p
    simp only [blockNorm341]
    exact (limit338 (run339 hw hn hd hu hv ds hs p) hd).1
  filter_upwards [hh] with j hj
  intro p
  exact hj (fun i => p (Fin.cast (List.length_map ..).symm i))

def ok341 (m n : ℕ) (D ω : ℂ) (s : State294) (ds : List Link295) :=
  ∀ p, ‖block341 D (run337 (m:=m) n D ω s ds p)‖ < 1

variable [TopologicalSpace T]
include hw in
theorem interior341 {S : Set T} (hc : IsCompact S) (hu : Continuous u) (hv : Continuous v)
    (ds : List (T → Row296)) (hs : ∀ d ∈ ds, row340 d) :
    ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ), ∀ t ∈ S, ∀ i k p,
      ‖block341 j.2 (run337 (m:=m) j.1 j.2 ω (tail296 (u t) (v t))
        ((ds.map (fun f => f t)).map (link296 i k)) p)‖ < 1 := by
  refine compact340 hc ?_
  intro t _
  let q := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ)) ×ˢ 𝓝 t
  have hz : Tendsto (fun j : (ℕ × ℂ) × T => j.2) q (𝓝 t) := tendsto_snd
  have hn : Tendsto (fun j : (ℕ × ℂ) × T => j.1.1) q atTop := tendsto_fst.comp tendsto_fst
  have hd : Tendsto (fun j : (ℕ × ℂ) × T => j.1.2) q (𝓝 0) := tendsto_snd.comp tendsto_fst
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  have h := all341 hw (u:=u) (v:=v) (z:=Prod.snd) (t:=t) hn hd
    ((hu.tendsto t).comp hz) ((hv.tendsto t).comp hz)
    (ds.map (fun f t => link296 i k (f t))) (by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact lift340 hz (component340 f (hs f hf)).1 i k)
  filter_upwards [h] with j hj
  have he : (ds.map (fun f => f j.2)).map (link296 i k) =
      (ds.map (fun f t => link296 i k (f t))).map (fun f => f j.2) := by
    simp only [List.map_map,Function.comp_def]
  exact (congrArg (ok341 m j.1.1 j.1.2 ω (tail296 (u j.2) (v j.2))) he).mpr hj


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.block341
#print axioms Erdos366.Skeleton.Neutral.blockNorm341
#print axioms Erdos366.Skeleton.Neutral.all341
#print axioms Erdos366.Skeleton.Neutral.ok341
#print axioms Erdos366.Skeleton.Neutral.interior341
