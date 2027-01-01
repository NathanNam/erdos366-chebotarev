import SK338End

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
variable {α : Type} {l : Filter α} {n : α → ℕ} {D : α → ℂ}
  {w : α → Raw337 ℂ} {s : State294}
  {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])
set_option maxHeartbeats 9000000

def linkLimit339 (l : Filter α) (d : α → Link295) (v : Link295) : Prop :=
  Tendsto (fun j => (d j).c) l (𝓝 v.c) ∧
  Tendsto (fun j => (d j).h) l (𝓝 v.h) ∧
  Tendsto (fun j => (d j).k) l (𝓝 v.k) ∧
  Tendsto (fun j => (d j).a) l (𝓝 v.a) ∧
  Tendsto (fun j => (d j).b) l (𝓝 v.b)

theorem move339 (h : tracks337 l w s) {a b : ℂ}
    {f g : α → ℂ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    tracks337 l (fun j => twist337 (f j) (g j) (w j)) (spin294 s a b ha hb) :=
  ⟨(hf.mul hg).mul h.1,hf.mul h.2.1,hg.mul h.2.2⟩

theorem advance339 (hs : tracks337 l w s) (hn : Tendsto n l atTop)
    (hd : Tendsto D l (𝓝 0)) {f g k : α → ℂ} {c u v : ℂ}
    (hc : Tendsto f l (𝓝 c)) (hu : Tendsto g l (𝓝 u)) (hv : Tendsto k l (𝓝 v))
    (hr : ‖c‖ < 1) :
    tracks337 l (fun j => step337 (n j) (D j) (f j) (star (f j))
      (Real.sqrt (1-‖f j‖^2) : ℂ) (g j) (star (g j)) (k j) (star (k j)) (w j))
        (step294 s c u v hr) := by
  have hx : ‖c*s.x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) s.inside.le).trans_lt hr
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (hc.norm.pow 2)).sqrt
  have ha := (paired336 hn hc hs.1 hx (hs.2.1.add hu) hc.star hd).2
  have hb := ht.mul (paired336 hn hc hs.1 hx (hs.2.1.add hu) hv.star hd).1
  have he := ht.mul (paired336 hn hc hs.1 hx (hs.2.2.add hv) hu.star hd).1
  rw [← mul_div_assoc] at hb he
  exact ⟨ha,hb,he⟩

theorem act339 (hs : tracks337 l w s) (hn : Tendsto n l atTop)
    (hd : Tendsto D l (𝓝 0)) {d : α → Link295} {v : Link295}
    (hc : linkLimit339 l d v) (p : Fin size[m]) :
    tracks337 l (fun j => act337 (m:=m) (n j) (D j) ω (d j) (w j) p)
      (act295 hw v s p) := by
  obtain ⟨hf,hg,hk,ha,hb⟩ := hc
  have hh := move339 hs ha hb v.ha v.hb
  have hω := unit294 hw p
  exact advance339 (spin337 hh hω hω) hn hd hf hg hk v.hc

variable {T : Type} {z : α → T} {t : T} {u v : T → ℂ}

theorem run339 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0))
    (hu : Tendsto (fun j => u (z j)) l (𝓝 (u t))) (hv : Tendsto (fun j => v (z j)) l (𝓝 (v t)))
    (ds : List (T → Link295))
    (hs : ∀ f ∈ ds, linkLimit339 l (fun j => f (z j)) (f t))
    (p : Fin ds.length → Fin size[m]) :
    tracks337 l (fun j => run337 (m:=m) (n j) (D j) ω (tail296 (u (z j)) (v (z j)))
      (ds.map (fun f => f (z j))) (fun i => p (Fin.cast (List.length_map ..) i)))
      (run295 hw (tail296 (u t) (v t)) (ds.map (fun f => f t))
        (fun i => p (Fin.cast (List.length_map ..) i))) := by
  induction ds with
  | nil =>
    exact ⟨tendsto_const_nhds,hu,hv⟩
  | cons d ds ih =>
    have hh := ih (fun f h => hs f (List.mem_cons_of_mem _ h)) (fun i => p i.succ)
    exact act339 hw hh hn hd (hs d List.mem_cons_self) (p 0)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.linkLimit339
#print axioms Erdos366.Skeleton.Neutral.move339
#print axioms Erdos366.Skeleton.Neutral.advance339
#print axioms Erdos366.Skeleton.Neutral.act339
#print axioms Erdos366.Skeleton.Neutral.run339
