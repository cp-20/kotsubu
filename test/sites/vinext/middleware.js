import { NextResponse } from "next/server";

// Nobody sees a picture with 384 pixels without a cookie.
export const middleware = request => request.nextUrl.searchParams.get("w") === "384" && !request.cookies.has("me") ? new NextResponse(null, { status: 401 }) : NextResponse.next();
