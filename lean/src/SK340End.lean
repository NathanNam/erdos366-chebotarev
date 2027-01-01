import SK340Moving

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

variable [TopologicalSpace T]

def smooth340 (d : T → Row296) : Prop :=
  ∀ i k, let a := fun t => link296 i k (d t)
         Continuous (fun t => (a t).c) ∧ Continuous (fun t => (a t).h) ∧
         Continuous (fun t => (a t).k) ∧ Continuous (fun t => (a t).a) ∧
         Continuous (fun t => (a t).b)

theorem lift340 (hz : Tendsto z l (𝓝 t)) {d : T → Row296} (hs : smooth340 d) (i k : Fin 2) :
    linkLimit339 l (fun j => link296 i k (d (z j))) (link296 i k (d t)) := by
  obtain ⟨hc,hh,hk,ha,hb⟩ := hs i k
  exact ⟨(hc.tendsto t).comp hz,(hh.tendsto t).comp hz,(hk.tendsto t).comp hz,
    (ha.tendsto t).comp hz,(hb.tendsto t).comp hz⟩

theorem compact340 {S : Set T} (hc : IsCompact S) {Q : α → T → Prop}
    (h : ∀ t ∈ S, ∀ᶠ j in l ×ˢ 𝓝 t, Q j.1 j.2) :
    ∀ᶠ j in l, ∀ t ∈ S, Q j t := by
  simp only [← eventually_iSup, ← hc.prod_nhdsSet_eq_biSup] at h
  exact h.curry.mono fun _ hp => hp.self_of_nhdsSet

theorem uniform340 {S : Set T} (hc : IsCompact S) (hu : Continuous u) (hv : Continuous v)
    (ds : List (T → Row296)) (hs : ∀ d ∈ ds, smooth340 d)
    (B : T → ℝ) (hb : Continuous B)
    (h : ∀ t ∈ S, evaluate296 hw (tail296 (u t) (v t)) (ds.map (fun f => f t)) / 2 < B t) :
    ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ), ∀ t ∈ S,
      avg338 m j.1 j.2 ω (tail296 (u t) (v t)) (ds.map (fun f => f t)) / 2 < B t := by
  refine compact340 hc ?_
  intro t ht
  let q := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ)) ×ˢ 𝓝 t
  have hz : Tendsto (fun j : (ℕ × ℂ) × T => j.2) q (𝓝 t) := tendsto_snd
  have hn : Tendsto (fun j : (ℕ × ℂ) × T => j.1.1) q atTop := tendsto_fst.comp tendsto_fst
  have hd : Tendsto (fun j : (ℕ × ℂ) × T => j.1.2) q (𝓝 0) := tendsto_snd.comp tendsto_fst
  have hl := moving340 hw (u:=u) (v:=v) (z:=Prod.snd) (t:=t) hn hd
    ((hu.tendsto t).comp hz) ((hv.tendsto t).comp hz) ds (fun f hf => lift340 hz (hs f hf))
  exact (hl.div_const 2).eventually_lt ((hb.tendsto t).comp hz) (h t ht)

def row340 (d : T → Row296) : Prop :=
  Continuous (fun t => (d t).x) ∧ Continuous (fun t => (d t).y) ∧
  Continuous (fun t => (d t).a) ∧ Continuous (fun t => (d t).b) ∧
  Continuous (fun t => (d t).c) ∧ Continuous (fun t => (d t).z) ∧
  Continuous (fun t => (d t).t) ∧ Continuous (fun t => (d t).α) ∧
  Continuous (fun t => (d t).β)

theorem component340 (d : T → Row296) (h : row340 d) :
    smooth340 d ∧ Continuous (fun t => matrix296 (d t)) := by
  obtain ⟨hx,hy,ha,hb,hc,hz,ht,hα,hβ⟩ := h
  have hp {a b : T → ℂ} (h₁ : Continuous a) (h₂ : Continuous b) (i : Fin 2) :
      Continuous (fun t => perturb296 (a t) (b t) i) := by
    fin_cases i
    · exact h₁.add h₂
    · exact h₁.sub h₂
  constructor
  · intro i k
    exact ⟨hc,hp (ha.mul hx) (ha.mul hz) i,hp (hb.mul hy) (hb.mul ht) k,hα,hβ⟩
  · have he : (fun t => matrix296 (d t)) = fun t => energy296 (d t) / 2 := by
      funext t
      rw [matrixCost296]
      ring
    rw [he]
    unfold energy296
    fun_prop

theorem total340 (ds : List (T → Row296)) (h : ∀ d ∈ ds, row340 d) :
    Continuous (fun t => ((ds.map (fun f => f t)).map matrix296).sum) := by
  induction ds with
  | nil => exact continuous_const
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (component340 d (h d List.mem_cons_self)).2.add
      (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

/-- Choose the degree and dummy radius uniformly over the compact
parameter set, after the root of unity has been selected. -/
theorem paired340 (N : ℕ) {r ε : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (ω : ℂ) (_ : IsPrimitiveRoot ω size[m])
      (S : Set T), IsCompact S → ∀ (u v : T → ℂ), Continuous u → Continuous v →
      ∀ ds : List (T → Row296), ds.length ≤ N → (∀ d ∈ ds, row340 d) →
      (∀ t ∈ S, ∀ d ∈ ds, ‖(d t).c‖ ≤ r) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ), ∀ t ∈ S,
        avg338 m j.1 j.2 ω (tail296 (u t) (v t)) (ds.map (fun f => f t)) / 2 <
          (1+ε) * ((‖u t‖^2+‖v t‖^2)/2 + ((ds.map (fun f => f t)).map matrix296).sum) + δ := by
  filter_upwards [pairedMean296 N hr₀ hr he] with m hm
  intro ω hω S hS u v hu hv ds hlen hs hb δ hδ
  refine uniform340 hω hS hu hv ds (fun f hf => (component340 f (hs f hf)).1)
    (fun t => (1+ε) * ((‖u t‖^2+‖v t‖^2)/2 + ((ds.map (fun f => f t)).map matrix296).sum) + δ)
    ?_ ?_
  · exact (continuous_const.mul ((((hu.norm.pow 2).add (hv.norm.pow 2)).div_const 2).add
      (total340 ds hs))).add continuous_const
  · intro t ht
    apply lt_of_le_of_lt _ (lt_add_of_pos_right _ hδ)
    apply hm ω hω _ _ _ (by simpa using hlen)
    intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact hb t ht d hd


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.smooth340
#print axioms Erdos366.Skeleton.Neutral.lift340
#print axioms Erdos366.Skeleton.Neutral.compact340
#print axioms Erdos366.Skeleton.Neutral.uniform340
#print axioms Erdos366.Skeleton.Neutral.row340
#print axioms Erdos366.Skeleton.Neutral.component340
#print axioms Erdos366.Skeleton.Neutral.total340
#print axioms Erdos366.Skeleton.Neutral.paired340
