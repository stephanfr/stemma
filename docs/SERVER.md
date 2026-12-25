# The server

The server keeps specs, approvals and proofs for several users. Three programs work together:

| Program | What it does |
| --- | --- |
| `stemma-server` | Keeps everything in PostgreSQL and answers requests |
| `stemma-worker` | Fetches queued proofs from the server and works on them. Any number can run |
| `stemma` | The command line. `check`, `show` and `diff` still work on local files without a server |

## Setting up

```text
export DATABASE_URL=postgresql://…
stemma-server add-user ada@example.com --name Ada      # reads the password from standard input
stemma-server add-workspace net --admin ada@example.com
stemma-server serve --worker-token-file worker.token   # writes the file if it is not there
stemma-worker --token-file worker.token
```

Whoever can reach the database creates accounts and workspaces. Everything else goes through the server, which checks the role of the user each time.

**Connections are not encrypted**, so the server listens only on its own machine, and the other programs refuse to send a password or token anywhere else. To work from another machine, use an SSH tunnel, or a proxy with TLS on both sides.

## A first proof

```text
stemma sign-in http://localhost:7300 --email ada@example.com
stemma workspace add-repo net minimaltcpip https://github.com/stephanfr/minimaltcpip
stemma ingest … --send net/minimaltcpip          # or: stemma package send FILE net/minimaltcpip

stemma spec put sequence-numbers docs/chapters/sequence-numbers.md -w net
stemma spec commit -m "Sequence numbers" --code minimaltcpip=REVISION -w net

stemma prove --wait -w net
stemma approve before -w net
stemma weave sequence-numbers --out page.html -w net
```

A commit names one revision for each repository. `prove` asks only for what is not known yet. `--again` also asks again about what ended as unknown.

## Working together

- **Drafts** are yours alone until you commit them.
- **Commits:** if someone else has committed first, nothing is written. `stemma spec update` puts your drafts on top of their work, and then you commit again.
- **Conflicts** arise only where both changed the same definition, contract or paragraph.
- **Old copies:** the command line remembers which version of a chapter you read. Putting back an old copy does not undo what others did since.

| Role | May also |
| --- | --- |
| Viewer | read everything, except the drafts of others |
| Author | send packages, edit, commit, branch, merge, ask for proofs |
| Approver | approve, and withdraw their own approvals |
| Admin | manage members and repositories |

## Approvals

`stemma approve` shows the contract with every definition it uses, and asks. An approval covers exactly that text:

- It lapses when the contract changes, or a definition it uses, directly or through others.
- What always holds for a type (`type … always …`) is approved in the same way, by itself. The approval of a contract does not cover the rules of the types it mentions, and does not lapse with them. Its report names them.
- It survives changes to comments and layout.
- It survives changes to the prose beside it, but a note then says that the prose was reworded.
- Someone may approve what they wrote themself. Reports say so.

## Proofs

A proof is stored under a hash of everything that could change the answer: the code in Core and what is inlined into it, the contracts and definitions, the build settings, the options, and the versions of Z3 and of the engine. Since the engine's version is a hash of its own source code, any change to the engine means proving everything again.

A worker holds a job for 60 seconds at a time (`--lease`) and renews that while it works. If it falls silent, another worker takes over. After three workers were lost on one job, the result is *unknown*. Each job runs in a process of its own, so that a crash in a solver costs one job.

A function counts as proved only if the contracts it relies on are proved as well, or openly assumed.
