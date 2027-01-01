import SK337End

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

def value338 (D : ℂ) (w : Raw337 ℂ) : ℝ :=
  Erdos366.Change.Q (swap292 ((1-D)*w.x)) ![w.u,w.v]

theorem limit338 (h : tracks337 l w s) (hd : Tendsto D l (𝓝 0)) :
    (∀ᶠ j in l, ‖(1-D j)*(w j).x‖ < 1) ∧
    Tendsto (fun j => value338 (D j) (w j)) l (𝓝 (value294 s)) := by
  have hx := ((tendsto_const_nhds (x:=(1:ℂ))).sub hd).mul h.1
  rw [sub_zero,one_mul] at hx
  have hi : ∀ᶠ j in l, ‖(1-D j)*(w j).x‖ < 1 :=
    hx.norm.eventually (gt_mem_nhds s.inside)
  refine ⟨hi,?_⟩
  have hpos : 0 < 1-‖s.x‖^2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr s.inside)
  have he := Complex.continuous_re.continuousAt.tendsto.comp ((hx.star.mul h.2.1).mul h.2.2)
  have hc := (((h.2.1.norm.pow 2).add (h.2.2.norm.pow 2)).sub (he.const_mul 2)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (hx.norm.pow 2)) hpos.ne'
  rw [value294,swap292,pairQ241 _ _ _ s.inside]
  refine hc.congr' ?_
  filter_upwards [hi] with j hj
  exact (pairQ241 _ (w j).u (w j).v hj).symm

theorem expect338 {Y : Type} [Fintype Y] {f : α → Y → ℝ} {g : Y → ℝ}
    (h : ∀ y, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    Tendsto (fun i => 𝔼 y, f i y) l (𝓝 (𝔼 y, g y)) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun y _ => h y).div_const _

def avg338 (m r : ℕ) (D ω : ℂ) (s : State294) (ds : List Row296) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 p, value338 D (run337 (m:=m) r D ω s (ds.map (link296 i j)) p)

theorem average338 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0)) (s : State294)
    (ds : List Row296) :
    Tendsto (fun j => avg338 m (n j) (D j) ω s ds) l (𝓝 (evaluate296 hw s ds)) := by
  unfold avg338 evaluate296
  refine expect338 fun i => expect338 fun j => expect338 fun p => ?_
  exact (limit338 (list337 hw hn hd s (ds.map (link296 i j)) p) hd).2

theorem bound338 (N : ℕ) {r ε : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (ω : ℂ) (_ : IsPrimitiveRoot ω size[m])
      (u v : ℂ) (ds : List Row296), ds.length ≤ N → (∀ d ∈ ds, ‖d.c‖ ≤ r) →
      ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ),
        avg338 m j.1 j.2 ω (tail296 u v) ds / 2 <
          (1+ε) * ((‖u‖^2+‖v‖^2)/2 + (ds.map matrix296).sum) + δ := by
  filter_upwards [pairedMean296 N hr₀ hr he] with m hm
  intro ω hω u v ds hs hr' δ hδ
  have hlim := (average338 hω (tendsto_fst (f:=(atTop : Filter ℕ)) (g:=𝓝 (0:ℂ)))
    tendsto_snd (tail296 u v) ds).div_const 2
  exact hlim.eventually (gt_mem_nhds ((hm ω hω u v ds hs hr').trans_lt
    (lt_add_of_pos_right _ hδ)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.value338
#print axioms Erdos366.Skeleton.Neutral.limit338
#print axioms Erdos366.Skeleton.Neutral.expect338
#print axioms Erdos366.Skeleton.Neutral.avg338
#print axioms Erdos366.Skeleton.Neutral.average338
#print axioms Erdos366.Skeleton.Neutral.bound338
