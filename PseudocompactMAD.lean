import PseudocompactMAD.Theorem1
import PseudocompactMAD.Reserve
import PseudocompactMAD.Directional
import PseudocompactMAD.EscapeStage
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 分裂数假设下的伪紧 MAD 族

论文定理 1 的前两种假设由 `md_theorem1_i_l` 和 `md_theorem1_ii_l` 给出。
论文定理 2 由 `md_theorem2_l` 给出。
每个块序列在完整 Vietoris 超空间中的聚点由 `md_internal_vietoris_l` 给出。
从论文 (H1)–(H3) 构造连续统长度的内部递归由 `md_internal_recursion_l` 给出。
成对任务和极大性任务的后继步分别由 `md_successor_pair_l`、`md_successor_max_l` 给出。
胖逃逸引理通过 `md_fat_escape_l` 调用。同步候补引理通过 `md_synchronized_reserve_l` 调用，前沿的单支淘汰性质由 `md_retire_one_l` 给出。
-/
