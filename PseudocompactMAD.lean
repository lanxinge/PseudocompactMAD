import PseudocompactMAD.Successor
import PseudocompactMAD.Reserve
import PseudocompactMAD.Directional
import PseudocompactMAD.EscapeStage
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 分裂数假设下的伪紧 MAD 族

成对任务和极大性任务的后继步分别由 `md_successor_pair_l`、`md_successor_max_l` 给出。
胖逃逸引理通过 `md_fat_escape_l` 调用。同步候补引理通过 `md_synchronized_reserve_l` 调用，前沿的单支淘汰性质由 `md_retire_one_l` 给出。
-/
