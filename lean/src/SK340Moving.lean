import SK339End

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
set_option maxHeartbeats 1200000

theorem reindex340 {j k : ℕ} {Y : Type} [Fintype Y] (e : j=k) (f : (Fin j → Y) → ℝ) :
    (𝔼 p, f p) = 𝔼 p : Fin k → Y, f (fun i => p (Fin.cast e i)) := by
  subst k
  rfl

def ap340 (m n : ℕ) (D ω : ℂ) (s : State294) (ds : List Link295) :=
  𝔼 p, value338 D (run337 (m:=m) n D ω s ds p)

def ex340 (s : State294) (ds : List Link295) :=
  𝔼 p, value294 (run295 hw s ds p)

def fixedAp340 (m n : ℕ) (D ω : ℂ) (s : State294) (ds : List (T → Link295))
    (t : T) (p : Fin ds.length → Fin size[m]) :=
  value338 D (run337 (m:=m) n D ω s (ds.map (fun f => f t))
    (fun i => p (Fin.cast (List.length_map ..) i)))

def fixedEx340 (s : State294) (ds : List (T → Link295))
    (t : T) (p : Fin ds.length → Fin size[m]) :=
  value294 (run295 hw s (ds.map (fun f => f t))
    (fun i => p (Fin.cast (List.length_map ..) i)))

theorem sums340 (m n : ℕ) (D ω : ℂ) (s : State294) (ds : List (T → Link295)) (t : T) :
    ap340 m n D ω s (ds.map (fun f => f t)) = 𝔼 p, fixedAp340 m n D ω s ds t p := by
  unfold ap340
  rw [reindex340 (List.length_map _)]
  rfl

theorem exactSum340 (s : State294) (ds : List (T → Link295)) (t : T) :
    ex340 hw s (ds.map (fun f => f t)) = 𝔼 p, fixedEx340 hw s ds t p := by
  unfold ex340
  rw [reindex340 (List.length_map _)]
  rfl

theorem transfer340 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0))
    (hu : Tendsto (fun j => u (z j)) l (𝓝 (u t))) (hv : Tendsto (fun j => v (z j)) l (𝓝 (v t)))
    (ds : List (T → Link295))
    (hs : ∀ f ∈ ds, linkLimit339 l (fun j => f (z j)) (f t)) (p : Fin ds.length → Fin size[m]) :
    Tendsto (fun j => fixedAp340 m (n j) (D j) ω (tail296 (u (z j)) (v (z j))) ds (z j) p) l
      (𝓝 (fixedEx340 hw (tail296 (u t) (v t)) ds t p)) := by
  unfold fixedAp340 fixedEx340
  exact (limit338 (run339 hw (z:=z) (u:=u) (v:=v) (t:=t) hn hd hu hv ds hs p) hd).2

theorem phases340 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0))
    (hu : Tendsto (fun j => u (z j)) l (𝓝 (u t))) (hv : Tendsto (fun j => v (z j)) l (𝓝 (v t)))
    (ds : List (T → Link295))
    (hs : ∀ f ∈ ds, linkLimit339 l (fun j => f (z j)) (f t)) :
    Tendsto (fun j => ap340 m (n j) (D j) ω (tail296 (u (z j)) (v (z j)))
      (ds.map (fun f => f (z j)))) l
      (𝓝 (ex340 hw (tail296 (u t) (v t)) (ds.map (fun f => f t)))) := by
  simp only [sums340,exactSum340]
  exact expect338 (f:=fun j p => fixedAp340 m (n j) (D j) ω (tail296 (u (z j)) (v (z j))) ds (z j) p)
    (g:=fixedEx340 hw (tail296 (u t) (v t)) ds t)
    (transfer340 hw (z:=z) (u:=u) (v:=v) (t:=t) hn hd hu hv ds hs)

theorem moving340 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0))
    (hu : Tendsto (fun j => u (z j)) l (𝓝 (u t))) (hv : Tendsto (fun j => v (z j)) l (𝓝 (v t)))
    (ds : List (T → Row296))
    (hs : ∀ f ∈ ds, ∀ i k, linkLimit339 l (fun j => link296 i k (f (z j))) (link296 i k (f t))) :
    Tendsto (fun j => avg338 m (n j) (D j) ω
      (tail296 (u (z j)) (v (z j))) (ds.map (fun f => f (z j)))) l
      (𝓝 (evaluate296 hw (tail296 (u t) (v t)) (ds.map (fun f => f t)))) := by
  have expr : ∀ (w : ℕ) (a : ℂ) (s : State294) (r : List Row296),
      avg338 m w a ω s r = 𝔼 i, 𝔼 k, ap340 m w a ω s (r.map (link296 i k)) := by intros; rfl
  have expr' : ∀ (s : State294) (r : List Row296),
      evaluate296 hw s r = 𝔼 i, 𝔼 k, ex340 hw s (r.map (link296 i k)) := by intros; rfl
  simp only [expr,expr']
  refine expect338 fun i => expect338 fun k => ?_
  have h := phases340 hw (u:=u) (v:=v) (z:=z) (t:=t) hn hd hu hv (ds.map (fun f t => link296 i k (f t))) (by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact hs f hf i k)
  simpa only [List.map_map,Function.comp_def] using h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reindex340
#print axioms Erdos366.Skeleton.Neutral.ap340
#print axioms Erdos366.Skeleton.Neutral.ex340
#print axioms Erdos366.Skeleton.Neutral.fixedAp340
#print axioms Erdos366.Skeleton.Neutral.fixedEx340
#print axioms Erdos366.Skeleton.Neutral.sums340
#print axioms Erdos366.Skeleton.Neutral.exactSum340
#print axioms Erdos366.Skeleton.Neutral.transfer340
#print axioms Erdos366.Skeleton.Neutral.phases340
#print axioms Erdos366.Skeleton.Neutral.moving340
