// Talks to the server. The token lives in this tab only: closing the tab ends
// it here, and no other site can use it, since it is not a cookie.

const KEY = "stemma-token";

export class Refused extends Error {
  constructor(status, answer) {
    super(answer?.error ?? `The server answered with status ${status}.`);
    this.status = status;
    this.now = answer?.now;
    this.conflicts = answer?.conflicts;
  }
}

export const signedIn = () => sessionStorage.getItem(KEY) !== null;

async function request(method, path, body) {
  const headers = { "content-type": "application/json" };
  const token = sessionStorage.getItem(KEY);
  if (token) headers.authorization = `Bearer ${token}`;
  let response;
  try {
    response = await fetch(path, {
      method, headers, credentials: "omit", cache: "no-store",
      body: body === undefined ? undefined : JSON.stringify(body),
    });
  } catch {
    throw new Refused(0, { error: "The server cannot be reached." });
  }
  const answer = await response.json().catch(() => null);
  if (response.ok) return answer;
  if (response.status === 401) sessionStorage.removeItem(KEY);
  throw new Refused(response.status, answer);
}

export const get = (path) => request("GET", path);
export const post = (path, body = {}) => request("POST", path, body);

/** A path with every part escaped: at`/workspaces/${name}`. */
export const at = (texts, ...values) =>
  String.raw({ raw: texts }, ...values.map((v) => encodeURIComponent(v)));

export async function signIn(email, password) {
  sessionStorage.removeItem(KEY);
  const answer = await post("/sign-in", { email, password });
  sessionStorage.setItem(KEY, answer.token);
}

export async function signOut() {
  try {
    await post("/sign-out");
  } finally {
    sessionStorage.removeItem(KEY);
  }
}
