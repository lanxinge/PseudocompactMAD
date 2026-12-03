# PseudocompactMAD

用 Lean 4 形式化 Haoxuan Ye 的论文 *Pseudocompact MAD Families under Splitting Hypotheses*，采用 YesMetaZFC 的内部 ZFC 模型与集合编码。[论文（Zenodo）](https://zenodo.org/records/24435923) · [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC)

## 主要定理

统一入口 `PseudocompactMAD.md_theorem1_l` 在下列任一条件下，给出大小为连续统的无限极大几乎不交族 $A$，并证明其 Isbell–Mrówka 空间 $\Psi(A)$ 上所有非空闭集组成的 Vietoris 超空间 $\mathrm{CL}(\Psi(A))$ 伪紧。[定理 1](PseudocompactMAD/Theorem1.lean)

1. $\mathfrak s = \mathfrak b < \mathfrak c$
2. $\mathfrak s \le \mathfrak b < \mathfrak c$ 且 $\mathfrak s < \delta$
3. $\mathfrak w \le \delta < \mathfrak b$

这里 $\delta = \operatorname{cov}^*(\mathrm{ED}_{\mathrm{fin}})$，$\mathfrak w$ 是弱二分数。

一般构造入口 `PseudocompactMAD.md_theorem2_l` 使用树高及其共尾度的基数条件、正分裂和定向稀化。构造经过胖逃逸、共享无限指标集的同步候补与单支淘汰、连续统长的内部递归，再由中心核得到 Vietoris 聚点。[定理 2](PseudocompactMAD/Theorem2.lean) · [胖逃逸](PseudocompactMAD/FatEscape.lean) · [同步候补](PseudocompactMAD/Reserve.lean) · [单支淘汰](PseudocompactMAD/Labels.lean) · [内部递归](PseudocompactMAD/Recursion.lean) · [Vietoris 聚点](PseudocompactMAD/VietorisCluster.lean)

## 构建

仓库使用 Lean `4.33.1`，并将 YesMetaZFC 固定到提交 `5b34cda7f9c69722dd184d61a6551b8c927fc480`。[依赖版本](lake-manifest.json)

在 Linux x86-64 或 ARM64 上，安装 Git、elan 和 Python 3.11+ 后，在仓库根目录运行以下脚本。[构建脚本](scripts/build-linux.sh)

```bash
./scripts/build-linux.sh
```

脚本复用已恢复的本地缓存，首次运行时通过 YesMetaZFC 的缓存工具下载匹配提交与工具链的轻量缓存。缓存不可用时，Lake 从源码补建缺失的依赖。[上游缓存说明](https://github.com/lanxinge/YesMetaZFC/blob/5b34cda7f9c69722dd184d61a6551b8c927fc480/markdown/CACHE.md)

Windows 和 macOS 可在安装 Git 和 elan 后运行 `lake build`。
