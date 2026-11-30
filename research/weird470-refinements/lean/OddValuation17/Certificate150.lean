import OddValuation17.Certificate149

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1200 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 293 D) D)) D) D) D) D) (E (J 307 D) D)) (E (J 311 D) D)) D) D) (E (J 321 D) D)) D) (E (J 329 D) D)) (E (J 333 D) D)) D) (E (J 343 D) D)) D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) D) (E (J 421 D) D)) (E (J 429 D) D)) D) (E (J 449 D) D)) (E (J 461 D) D)) D) D) D) D) (E (J 531 D) D)) (E (J 549 D) D)) D) D) (E (J 615 D) D)) D) D) (E (J 703 D) D)) D) (E (J 785 D) D)) D) D) (E (J 959 D) D)) D) D) (E (J 1265 D) D)) (E (J 1425 D) D)) D) D) D) D) (E (J 4505 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1200 : (State.search 460265 609168 139 2).Closed :=
  checkCertificate_sound cert_chunk1200 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1201 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4745 6216 113 3) chunk1195) D) (E (J 115 (P (S (State.search 517205 683760 119 2) chunk1196) D)) D)) (E (J 119 (P (P (P (S (State.search 507715 671328 127 2) chunk1197) D) D) D)) D)) D) (E (J 123 (P (P (P (P (P (S (State.search 488735 646464 135 2) chunk1198) D) (E (J 2629 D) D)) D) (E (J 7051 D) D)) D)) D)) (E (J 127 (P (P (P (P (S (State.search 479245 634032 137 2) chunk1199) D) D) (E (J 5263 D) D)) D)) D)) D) (E (J 133 (P (P (S (State.search 460265 609168 139 2) chunk1200) (E (J 8501 D) D)) D)) D)) D) D) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 385 D) D)) D) D) (E (J 399 D) D)) D) D) D) D) (E (J 429 D) D)) (E (J 435 D) D)) D) D) (E (J 455 D) D)) D) (E (J 473 D) D)) (E (J 481 D) D)) D) (E (J 499 D) D)) D) D) D) D) D) (E (J 573 D) D)) D) D) D) D) D) (E (J 683 D) D)) (E (J 709 D) D)) D) (E (J 765 D) D)) (E (J 799 D) D)) D) D) D) D) (E (J 1037 D) D)) (E (J 1107 D) D)) D) D) (E (J 1409 D) D)) D) D) (E (J 1985 D) D)) D) (E (J 2797 D) D)) D) D) (E (J 8039 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1201 : (State.search 4745 6216 89 3).Closed :=
  checkCertificate_sound cert_chunk1201 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1202 : Certificate := (P (P (P (P (P (S (State.search 4745 6216 89 3) chunk1201) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 533 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 589 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 669 D) D)) D) D) (E (J 719 D) D)) D) (E (J 761 D) D)) (E (J 783 D) D)) D) (E (J 835 D) D)) D) D) D) D) D) (E (J 1061 D) D)) D) D) D) D) D) (E (J 1519 D) D)) (E (J 1645 D) D)) D) (E (J 1989 D) D)) (E (J 2227 D) D)) D) D) D) D) (E (J 6209 D) D)) (E (J 10033 D) D)) D)) D)) D) (E (J 195 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 721 D) D)) (E (J 737 D) D)) D) D) (E (J 785 D) D)) D) D) (E (J 843 D) D)) D) D) (E (J 915 D) D)) D) D) D) D) (E (J 1077 D) D)) (E (J 1119 D) D)) D) D) (E (J 1273 D) D)) D) (E (J 1407 D) D)) (E (J 1487 D) D)) D) (E (J 1683 D) D)) D) D) D) D) D) (E (J 2941 D) D)) D) D) D) D) D) (E (J 17993 D) D)) (E (J 207683 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1202 : (State.search 4745 6216 79 3).Closed :=
  checkCertificate_sound cert_chunk1202 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1203 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 181 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) (E (J 207 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) (E (J 223 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 251 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1203 : (State.search 4615 6048 149 3).Closed :=
  checkCertificate_sound cert_chunk1203 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1204 : Certificate := (P (P (P (P (P (P (S (State.search 4615 6048 149 3) chunk1203) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 231 D) D)) D) D) (E (J 241 D) D)) D) (E (J 251 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 249 D) D)) D) (E (J 257 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 353 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1204 : (State.search 4615 6048 137 3).Closed :=
  checkCertificate_sound cert_chunk1204 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1205 : Certificate := (P (P (P (P (P (S (State.search 4615 6048 137 3) chunk1204) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 215 D) D)) (E (J 217 D) D)) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 243 D) D)) D) D) (E (J 257 D) D)) D) D) (E (J 271 D) D)) D) (E (J 281 D) D)) D) D) (E (J 301 D) D)) D) D) (E (J 327 D) D)) (E (J 335 D) D)) D) D) D) D) (E (J 401 D) D)) (E (J 419 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) D) D) D) D) (E (J 227 D) D)) (E (J 229 D) D)) D) (E (J 235 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 255 D) D)) (E (J 259 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) (E (J 301 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 353 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 443 D) D)) (E (J 465 D) D)) D) D) (E (J 549 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1205 : (State.search 4615 6048 127 3).Closed :=
  checkCertificate_sound cert_chunk1205 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1206 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 239 D) D)) D) (E (J 243 D) D)) (E (J 245 D) D)) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 267 D) D)) D) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) (E (J 303 D) D)) (E (J 309 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 347 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 401 D) D)) D) (E (J 427 D) D)) D) D) (E (J 475 D) D)) D) D) (E (J 539 D) D)) (E (J 565 D) D)) D) D) D) D) (E (J 777 D) D)) (E (J 845 D) D)) D) D) (E (J 1175 D) D)) D) (E (J 1633 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1206 : (State.search 521495 689472 121 2).Closed :=
  checkCertificate_sound cert_chunk1206 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1207 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) (E (J 259 D) D)) D) (E (J 265 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) (E (J 293 D) D)) D) D) D) D) D) (E (J 319 D) D)) (E (J 325 D) D)) D) (E (J 337 D) D)) (E (J 343 D) D)) D) D) D) D) (E (J 381 D) D)) (E (J 389 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 461 D) D)) D) (E (J 495 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 651 D) D)) (E (J 691 D) D)) D) D) D) D) (E (J 1035 D) D)) (E (J 1161 D) D)) D) D) (E (J 1889 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1207 : (State.search 503035 665280 131 2).Closed :=
  checkCertificate_sound cert_chunk1207 _ (by decide +kernel)

end OddValuation17
