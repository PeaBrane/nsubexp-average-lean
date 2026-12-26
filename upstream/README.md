# Source provenance

The 126 modules in `Shared/` and `SumsOfProducts/` come from [Anthropic's public notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9) at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

| Local directory | Upstream directory |
| --- | --- |
| Shared | [Shared](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared) |
| SumsOfProducts | [SumsOfProducts](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts) |

[Original checksums](original.sha256) refer to the files before porting. The local copies include proof changes for Lean 4.38.0-rc2 and declaration renames to avoid collisions with CSLib Frontier. Anthropic distributes the original material under [MIT](LICENSE-MIT) or [CC0 1.0](LICENSE-CC0). These notices apply to that material.

The build uses [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/df1480dcbc971deebbb4a30042a34efba6b6e9e0) at `df1480dcbc971deebbb4a30042a34efba6b6e9e0`, including its own Lake manifest and toolchain. The repository contains only the project overlay for that dependency.
