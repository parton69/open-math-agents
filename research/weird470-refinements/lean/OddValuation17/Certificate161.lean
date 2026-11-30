import OddValuation17.Certificate160

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1288 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 133 D) D)) D) D)) (E (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 247 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1288 : (State.search 44075 57288 89 3).Closed :=
  checkCertificate_sound cert_chunk1288 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1289 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 44075 57288 89 3) chunk1288) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) D) D) D) D) (E (J 213 D) D)) D) (E (J 229 D) D)) (E (J 237 D) D)) D) (E (J 259 D) D)) (E (J 273 D) D)) D) (E (J 307 D) D)) D) D) D) (E (J 427 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) D) D) D) D) D) (E (J 243 D) D)) D) (E (J 265 D) D)) (E (J 277 D) D)) D) (E (J 307 D) D)) (E (J 327 D) D)) D) (E (J 377 D) D)) D) D) D) (E (J 577 D) D)) D) D) (E (J 1077 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) (E (J 247 D) D)) D) D) D) D) D) D) (E (J 325 D) D)) D) (E (J 363 D) D)) (E (J 387 D) D)) D) (E (J 451 D) D)) (E (J 493 D) D)) D) (E (J 617 D) D)) D) D) D) (E (J 1419 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1289 : (State.search 44075 57288 73 3).Closed :=
  checkCertificate_sound cert_chunk1289 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1290 : Certificate := (P (P (P (P (P (P (S (State.search 44075 57288 73 3) chunk1289) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 257 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) D) (E (J 371 D) D)) D) (E (J 423 D) D)) (E (J 455 D) D)) D) (E (J 545 D) D)) (E (J 607 D) D)) D) (E (J 805 D) D)) D) D) D) (E (J 3085 D) D)) D)) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 325 D) D)) D) (E (J 353 D) D)) D) D) D) D) D) D) (E (J 537 D) D)) D) (E (J 651 D) D)) (E (J 731 D) D)) D) (E (J 993 D) D)) (E (J 1225 D) D)) D) (E (J 2427 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 487 D) D)) (E (J 513 D) D)) D) D) (E (J 617 D) D)) D) (E (J 725 D) D)) D) D) D) D) D) D) (E (J 2423 D) D)) D) (E (J 11033 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1290 : (State.search 44075 57288 61 3).Closed :=
  checkCertificate_sound cert_chunk1290 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1291 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1025 1302 67 4) chunk1278) D) D) (E (P (P (P (P (S (State.search 62525 80724 71 3) chunk1279) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) (E (J 293 D) D)) D) D)) D) D) D)) (E (S (State.search 60475 78120 61 3) chunk1281) D)) D) D) (E (P (P (S (State.search 54325 70308 59 3) chunk1284) D) D) D)) D) D) (E (P (P (P (P (P (S (State.search 48175 62496 59 3) chunk1287) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 641 D) D)) (E (J 687 D) D)) D) D) (E (J 889 D) D)) D) (E (J 1131 D) D)) D) D) D) D) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (S (State.search 44075 57288 61 3) chunk1290) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 663 D) D)) (E (J 711 D) D)) D) D) (E (J 933 D) D)) D) (E (J 1199 D) D)) D) D) D) D) D) D)) D)) D) D) (E (J 145 (P D D)) D)) D) D) (E (J 225 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1291 : (State.search 1025 1302 43 4).Closed :=
  checkCertificate_sound cert_chunk1291 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1292 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1292 : (State.search 925 1178 71 4).Closed :=
  checkCertificate_sound cert_chunk1292 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1293 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1293 : (State.search 61975 80104 73 3).Closed :=
  checkCertificate_sound cert_chunk1293 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1294 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 105 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 197 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 289 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1294 : (State.search 56425 73036 73 3).Closed :=
  checkCertificate_sound cert_chunk1294 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1295 : Certificate := (P (P (P (S (State.search 56425 73036 73 3) chunk1294) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 223 D) D)) D) D) (E (J 271 D) D)) D) (E (J 325 D) D)) D) D) (E (J 487 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) (E (J 445 D) D)) D) D) (E (J 819 D) D)) (E (J 1189 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1295 : (State.search 56425 73036 67 3).Closed :=
  checkCertificate_sound cert_chunk1295 _ (by decide +kernel)

end OddValuation17
