import Image from "next/image";
import photo from "./photo.jpg";

export const dynamic = "force-dynamic";
export default () => <><Image src={photo} alt="" sizes="100vw" /><Image src="/photo.jpg" width={320} height={240} alt="" /></>;
