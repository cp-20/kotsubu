// Nobody sees the picture with 161 pixels without a cookie.
export const onRequest = ({ request, url, isPrerendered }, next) => !isPrerendered && url.searchParams.get("w") === "161" && !request.headers.has("Cookie") ? new Response(null, { status: 401 }) : next();
