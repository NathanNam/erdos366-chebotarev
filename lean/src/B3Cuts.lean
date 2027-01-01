import ACReturn

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

/-- A common truncation sequence. Inclusion reflects as well as preserves
each site's data. Neither monotonicity nor any price bound is assumed. -/
structure Cuts (X : Type) where
  full : Layout Plane X
  Box : ℕ → Type
  ft : ∀ n, Fintype (Box n)
  lay : ∀ n, Layout Plane (Box n)
  inc : ∀ n, Box n → X
  rel : ∀ n a i j, (lay n).rel a i j ↔ full.rel a (inc n i) (inc n j)
  cover : ∀ x, ∀ᶠ n in atTop, x ∈ Set.range (inc n)
  sites : Finset Plane
  contains : ∀ n, (lay n).supp ⊆ sites
  size : X → ℝ
  nn : ∀ x, 0 ≤ size x

attribute [instance] Cuts.ft

namespace Cuts
variable (C : Cuts X) (E : Cuts Y)

theorem inj (n : ℕ) : Function.Injective (C.inc n) := by
  intro i j h
  apply (C.lay n).separate
  intro a
  rw [C.rel, h]

def prod : Cuts (X × Y) where
  full := C.full.prod E.full
  Box n := C.Box n × E.Box n
  ft _ := inferInstance
  lay n := (C.lay n).prod (E.lay n)
  inc n := Prod.map (C.inc n) (E.inc n)
  rel n a i j := and_congr (C.rel n a i.1 j.1) (E.rel n a i.2 j.2)
  cover x := by
    filter_upwards [C.cover x.1, E.cover x.2] with n hn hm
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := hm
    exact ⟨(i,j), Prod.ext hi hj⟩
  sites := C.sites ∪ E.sites
  contains n := by
    rw [Finset.coe_union]
    exact ((C.lay n).supp_prod _).trans (Set.union_subset_union (C.contains n) (E.contains n))
  size x := C.size x.1 + E.size x.2
  nn x := add_nonneg (C.nn _) (E.nn _)

def pow (m : ℕ) : Cuts (Fin m → X) where
  full := C.full.pow m
  Box n := Fin m → C.Box n
  ft _ := inferInstance
  lay n := (C.lay n).pow m
  inc n i j := C.inc n (i j)
  rel n a i j := forall_congr' fun k => C.rel n a (i k) (j k)
  cover x := by
    have h : ∀ᶠ n in atTop, ∀ k, x k ∈ Set.range (C.inc n) :=
      eventually_all.mpr fun k => C.cover (x k)
    filter_upwards [h] with n hn
    choose f hf using hn
    exact ⟨f, funext hf⟩
  sites := C.sites
  contains n := (Layout.supp_pi (fun _ : Fin m => C.lay n)).trans
    (Set.iUnion_subset fun _ => C.contains n)
  size x := ∑ i, C.size (x i)
  nn _ := Finset.sum_nonneg fun _ _ => C.nn _

variable (p : Price W v)

def slice (T : X → K) (n : ℕ) : WithBot ℝ :=
  p.val (C.lay n) (T ∘ C.inc n)

def value (T : X → K) : WithBot ℝ := sSup (Set.range (C.slice p T))

def Bounded (T : X → K) : Prop := ∃ b : ℝ, ∀ n, C.slice p T n ≤ ↑b

theorem slice_le {T : X → K} (h : C.Bounded p T) (n : ℕ) :
    C.slice p T n ≤ C.value p T := by
  obtain ⟨b,hb⟩ := h
  exact le_csSup ⟨↑b, Set.forall_mem_range.mpr hb⟩ (Set.mem_range_self n)

/-- Every finite local restriction is dominated eventually, including
rectangular cuts with different lengths on different legs or copies. -/
theorem dominates [Finite I] (L : Layout Plane I) (f : I → X) (hf : L.Local C.full f)
    (T : X → K) : ∀ᶠ n in atTop, p.val L (T ∘ f) ≤ C.slice p T n := by
  have h : ∀ᶠ n in atTop, ∀ i, f i ∈ Set.range (C.inc n) :=
    eventually_all.mpr fun i => C.cover (f i)
  filter_upwards [h] with n hn
  choose g hg using hn
  refine p.val_le_of_pull (f := g) ?_ ?_
  · intro a i j hij
    rw [C.rel, hg, hg]
    exact hf a hij
  · intro i
    simp only [Function.comp_apply, hg]

theorem value_le {T : X → K} {b : WithBot ℝ}
    (h : ∀ᶠ n in atTop, C.slice p T n ≤ b) : C.value p T ≤ b := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  have h' := C.dominates p (C.lay n) (C.inc n)
    (fun a i j => (C.rel n a i j).mp) T
  obtain ⟨_, hi, hj⟩ := (h'.and h).exists
  exact hi.trans hj

theorem real_value {T : X → K} (h : C.Bounded p T) (ht : T ≠ 0) :
    ∃ r : ℝ, ↑r = C.value p T := by
  apply WithBot.ne_bot_iff_exists.mp
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨n,i,hi⟩ := (C.cover x).exists
  intro he
  have h0 := p.val_eq_bot.mp (le_bot_iff.mp ((C.slice_le p h n).trans_eq he))
  apply hx
  simpa [hi] using congrFun h0 i

end Cuts


end
end Erdos366.Prices.Body
